use super::{HashMap, Res, Unit};

fn components(edges: &[Vec<usize>], removed: &[bool]) -> Vec<usize> {
    let n = edges.len();
    let mut backward = vec![vec![]; n];
    for (i, calls) in edges.iter().enumerate() {
        for &j in calls {
            backward[j].push(i);
        }
    }
    let mut seen = removed.to_vec();
    let mut finished = Vec::with_capacity(n);
    let mut stack = vec![];
    for start in 0..n {
        if std::mem::replace(&mut seen[start], true) {
            continue;
        }
        stack.push((start, 0));
        while let Some((at, k)) = stack.pop() {
            if k == edges[at].len() {
                finished.push(at);
            } else {
                let next = edges[at][k];
                stack.push((at, k + 1));
                if !std::mem::replace(&mut seen[next], true) {
                    stack.push((next, 0));
                }
            }
        }
    }
    let mut roots: Vec<_> = (0..n).collect();
    let mut todo = vec![];
    let mut group = vec![];
    seen.copy_from_slice(removed);
    for start in finished.into_iter().rev() {
        if std::mem::replace(&mut seen[start], true) {
            continue;
        }
        todo.push(start);
        let mut root = start;
        while let Some(i) = todo.pop() {
            group.push(i);
            root = root.max(i);
            for &j in &backward[i] {
                if !std::mem::replace(&mut seen[j], true) {
                    todo.push(j);
                }
            }
        }
        for i in group.drain(..) {
            roots[i] = root;
        }
    }
    roots
}

fn inner_cycles(edges: &[Vec<usize>], roots: &[usize]) -> Vec<bool> {
    let removed: Vec<_> = roots.iter().enumerate().map(|(i, &r)| i == r).collect();
    if removed.iter().all(|r| *r) {
        return vec![false; roots.len()];
    }
    let sub = components(edges, &removed);
    edges
        .iter()
        .enumerate()
        .map(|(i, calls)| !removed[i] && calls.iter().any(|&j| !removed[j] && sub[j] == sub[i]))
        .collect()
}

fn choose_roots(edges: &[Vec<usize>], again: &[bool], editing: bool) -> (Vec<usize>, Vec<bool>) {
    let mut roots = components(edges, &vec![false; edges.len()]);
    let mut possible = Vec::new();
    loop {
        let mut inner = inner_cycles(edges, &roots);
        for (i, bad) in inner.iter_mut().enumerate() {
            *bad |= i != roots[i] && again[i];
        }
        if !editing || !inner.contains(&true) {
            return (roots, inner);
        }
        possible.resize(edges.len(), true);
        let mut next = vec![None; edges.len()];
        for (i, left) in possible.iter_mut().enumerate() {
            *left &= inner[i];
            if *left {
                next[roots[i]] = Some(i);
            }
        }
        if next.iter().all(Option::is_none) {
            return (roots, inner);
        }
        for r in &mut roots {
            if let Some(candidate) = next[*r] {
                *r = candidate;
            }
        }
    }
}

pub(super) struct Graph {
    calls: Vec<Vec<usize>>,
}

impl Graph {
    pub(super) fn build(units: &mut [Unit], order: &[String], editing: bool) -> Res<Self> {
        if !order.iter().eq(units.iter().map(|u| &u.name)) {
            return Err("function order differs from the call graph".into());
        }
        let index: HashMap<_, _> = order.iter().enumerate().map(|(i, n)| (n, i)).collect();
        let mut calls = units
            .iter()
            .map(|u| {
                u.calls
                    .iter()
                    .map(|n| {
                        index
                            .get(n)
                            .copied()
                            .ok_or_else(|| format!("missing callee {n}"))
                    })
                    .collect::<Res<Vec<_>>>()
            })
            .collect::<Res<Vec<_>>>()?;
        let again: Vec<_> = units.iter().map(|u| u.again).collect();
        let (roots, inner) = choose_roots(&calls, &again, editing);
        for (i, u) in units.iter_mut().enumerate() {
            let r = roots[i];
            u.cycle = calls[i]
                .iter()
                .filter(|&&j| roots[j] == r)
                .map(|&j| order[j].clone())
                .collect();
            if u.cycle.is_empty() {
                continue;
            }
            if r == i {
                u.again = true;
                continue;
            }
            let root = &order[r];
            if inner[i] {
                return Err(format!(
                    "{}: {} and {} call each other in a way that is not supported yet\n  hint: every way around must pass through {}",
                    u.file, root, u.name, root
                ));
            }
            calls[i].retain(|&j| j != r);
            calls[i].push(r);
            u.calls.retain(|c| c != root);
            u.calls.push(root.clone());
            if !u.cycle.contains(root) {
                u.cycle.push(root.clone());
            }
            u.back = Some(root.clone());
        }
        Ok(Self { calls })
    }

    pub(super) fn callees<'a>(&self, i: usize, units: &'a [Unit]) -> Vec<&'a Unit> {
        self.calls[i].iter().map(|&j| &units[j]).collect()
    }

    pub(super) fn local(&self, name: &str, units: &[Unit]) -> bool {
        let Some(last) = units.len().checked_sub(1) else {
            return false;
        };
        units[last].name == name
            && units[last].cycle.is_empty()
            && self.calls[last].iter().all(|&i| units[i].cycle.is_empty())
            && units.iter().all(|u| {
                !u.trusted && u.given.is_none()
                    && matches!(u.face.as_slice(), [super::Item::Fn(f)] if !f.ghost && f.name == u.name)
            })
    }

    pub(super) fn focus(&self, units: &mut Vec<Unit>, order: &mut Vec<String>) -> Vec<Vec<usize>> {
        let last = units.len() - 1;
        let mut keep = vec![false; units.len()];
        keep[last] = true;
        for &j in &self.calls[last] {
            keep[j] = true;
        }
        let mut which = keep.iter();
        units.retain(|_| *which.next().unwrap());
        let mut which = keep.iter();
        order.retain(|_| *which.next().unwrap());
        let n = units.len() - 1;
        let mut edges = vec![vec![]; n];
        edges.push((0..n).collect());
        edges
    }

    pub(super) fn dependencies(&self) -> Vec<Vec<usize>> {
        let mut seen = vec![usize::MAX; self.calls.len()];
        let mut todo = vec![];
        self.calls
            .iter()
            .enumerate()
            .map(|(i, calls)| {
                let mut below = vec![];
                todo.extend_from_slice(calls);
                while let Some(j) = todo.pop() {
                    if seen[j] != i {
                        seen[j] = i;
                        below.push(j);
                        todo.extend_from_slice(&self.calls[j]);
                    }
                }
                below.sort_unstable();
                below
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn reach(calls: &[Vec<usize>], skip: usize) -> Vec<Vec<bool>> {
        let n = calls.len();
        let mut paths = vec![vec![false; n]; n];
        for (i, row) in calls.iter().enumerate() {
            for &j in row {
                paths[i][j] = i != skip && j != skip;
            }
        }
        for k in 0..n {
            for i in 0..n {
                for j in 0..n {
                    paths[i][j] |= paths[i][k] && paths[k][j];
                }
            }
        }
        paths
    }

    #[test]
    fn all_small_graphs() {
        let n = 4;
        for bits in 0..1u32 << (n * n) {
            let calls: Vec<Vec<_>> = (0..n)
                .map(|i| (0..n).filter(|j| bits & (1 << (i * n + j)) != 0).collect())
                .collect();
            let paths = reach(&calls, n);
            let roots = components(&calls, &[false; 4]);
            let inner = inner_cycles(&calls, &roots);
            let graph = Graph { calls };
            let below = graph.dependencies();
            for i in 0..n {
                let root = (0..n)
                    .rev()
                    .find(|&j| i == j || paths[i][j] && paths[j][i])
                    .unwrap();
                assert_eq!(roots[i], root);
                assert_eq!(inner[i], i != root && reach(&graph.calls, root)[i][i]);
                assert!(below[i].iter().copied().eq((0..n).filter(|&j| paths[i][j])));
            }
        }
    }

    #[test]
    fn selected_entries_find_exactly_the_cycles_with_a_common_pivot() {
        let n = 4;
        for bits in 0..1u32 << (n * n) {
            let edges: Vec<Vec<_>> = (0..n)
                .map(|i| (0..n).filter(|j| bits & (1 << (i * n + j)) != 0).collect())
                .collect();
            let self_calls: Vec<_> = (0..n).map(|i| edges[i].contains(&i)).collect();
            let calls: Vec<Vec<_>> = (0..n)
                .map(|i| edges[i].iter().copied().filter(|&j| j != i).collect())
                .collect();
            let groups = components(&calls, &[false; 4]);
            let (original, fixed) = choose_roots(&calls, &self_calls, false);
            let (roots, bad) = choose_roots(&calls, &self_calls, true);
            let removed: Vec<_> = (0..n).map(|r| reach(&edges, r)).collect();
            assert_eq!(original, groups);
            for i in 0..n {
                let group = || (0..n).filter(|&j| groups[i] == groups[j]);
                assert!(group().all(|j| roots[i] == roots[j]));
                assert!(group().any(|r| r == roots[i]));
                assert_eq!(fixed[i], removed[groups[i]][i][i]);
                assert_eq!(bad[i], removed[roots[i]][i][i]);
                assert_eq!(
                    group().all(|j| !bad[j]),
                    group().any(|r| group().all(|j| !removed[r][j][j]))
                );
                if group().all(|j| !fixed[j]) {
                    assert_eq!(roots[i], original[i]);
                }
            }
        }
    }

    #[test]
    fn long_chain_does_not_recurse() {
        let n = 32768;
        let mut calls: Vec<_> = (0..n).map(|i| vec![(i + 1) % n]).collect();
        assert_eq!(components(&calls, &vec![false; n]), vec![n - 1; n]);
        calls[n - 1].clear();
        assert!(components(&calls, &vec![false; n]).into_iter().eq(0..n));
    }
}
