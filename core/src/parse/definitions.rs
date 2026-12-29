use std::collections::HashMap;
use std::ops::Deref;

#[derive(Clone)]
pub(super) struct Definitions<T> {
    items: Vec<T>,
    names: HashMap<String, usize>,
    name: fn(&T) -> &str,
}

impl<T: PartialEq> PartialEq for Definitions<T> {
    fn eq(&self, other: &Self) -> bool {
        self.items == other.items && self.names == other.names
    }
}

impl<T> Definitions<T> {
    pub(super) fn new(name: fn(&T) -> &str) -> Self {
        Self {
            items: Vec::new(),
            names: HashMap::new(),
            name,
        }
    }

    pub(super) fn push(&mut self, item: T) {
        let name = (self.name)(&item);
        self.names.entry(name.into()).or_insert(self.items.len());
        self.items.push(item);
    }

    pub(super) fn pop(&mut self) -> Option<T> {
        let item = self.items.pop()?;
        let name = (self.name)(&item);
        if self.position(name) == Some(self.items.len()) {
            self.names.remove(name);
        }
        Some(item)
    }

    pub(super) fn insert(&mut self, at: usize, item: T) {
        for index in self.names.values_mut() {
            if *index >= at {
                *index += 1;
            }
        }
        let entry = self.names.entry((self.name)(&item).into()).or_insert(at);
        *entry = (*entry).min(at);
        self.items.insert(at, item);
    }

    pub(super) fn position(&self, name: &str) -> Option<usize> {
        self.names.get(name).copied()
    }

    pub(super) fn named(&self, name: &str) -> Option<&T> {
        self.position(name).map(|k| &self.items[k])
    }

    pub(super) fn last_mut(&mut self) -> Option<&mut T> {
        self.items.last_mut()
    }
}

impl<T> Deref for Definitions<T> {
    type Target = [T];

    fn deref(&self) -> &Self::Target {
        &self.items
    }
}

#[cfg(test)]
mod tests {
    use super::Definitions;

    #[test]
    fn names_follow_the_first_declaration() {
        let mut items = Definitions::new(|s: &(String, usize)| &s.0);
        for (name, k) in [("a", 0), ("b", 1), ("a", 2)] {
            items.push((name.into(), k));
        }
        assert_eq!(items.position("a"), Some(0));
        items.pop();
        items.insert(1, ("b".into(), 3));
        items.insert(1, ("c".into(), 4));
        assert_eq!(items.position("b"), Some(2));
        assert_eq!(items.named("b").unwrap().1, 3);
        items.pop();
        assert_eq!(items.position("b"), Some(2));
        items.pop();
        assert_eq!(items.position("b"), None);
        items.pop();
        assert_eq!(items.position("c"), None);
        assert_eq!(items.position("a"), Some(0));
    }
}
