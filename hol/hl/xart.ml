open Fusion
open Xprelude

let read_val f =
  let ic = open_in_bin f in
  let v = input_value ic in
  close_in ic;
  v

let deps = function
  | Prefl _ | Pbeta _ | Passume _ | Paxiom _ | Pdef _ | Ptruth -> []
  | Ptrans (i, j) | Pmkcomb (i, j) | Peqmp (i, j) | Pdeduct (i, j)
  | Pconj (i, j) | Pmp (i, j) | Pchoose (_, i, j) -> [ i; j ]
  | Pabs (i, _) | Pinst (i, _) | Pinstt (i, _) | Pdeft (i, _, _, _)
  | Pconjunct1 i | Pconjunct2 i | Pdisch (_, i) | Pspec (_, i) | Pgen (_, i)
  | Pexists (_, _, i) | Pdisj1 (_, i) | Pdisj2 (_, i) | Psym i -> [ i ]
  | Pdisj_cases (i, j, k) -> [ i; j; k ]

let each_proof b f =
  let ic = open_in_bin (b ^ ".prf") in
  let k = ref 0 in
  (try
     while true do
       f !k (input_value ic : proof);
       incr k
     done
   with End_of_file -> ());
  close_in ic

let read_marks f =
  let ic = open_in f in
  let out = ref [] in
  (try
     while true do
       Scanf.sscanf (input_line ic) "%s %d" (fun n k -> out := (n, k) :: !out)
     done
   with End_of_file -> ());
  close_in ic;
  List.rev !out

type key =
  | Tv of string
  | Ta of string * int list
  | V of string * int
  | Vt of int
  | C of string * int
  | A of int * int
  | L of int * int

let () =
  let b = Sys.argv.(1) and marks = read_marks Sys.argv.(2) and dir = Sys.argv.(3) in
  let n : int = read_val (b ^ ".nbp") in
  let use : int array = read_val (b ^ ".use") in
  let names : string MapInt.t = read_val (b ^ ".thm") in
  let d = Array.make (3 * n) (-1) in
  let keep = Array.make n false in
  each_proof b (fun k (Proof (_, c)) ->
      (match c with Pdef _ | Pdeft _ -> keep.(k) <- true | _ -> ());
      if use.(k) >= 0 then keep.(k) <- true;
      List.iteri (fun i j -> d.((3 * k) + i) <- j) (deps c));
  for k = n - 1 downto 0 do
    if keep.(k) then
      for i = 0 to 2 do
        let j = d.((3 * k) + i) in
        if j >= 0 then keep.(j) <- true
      done
  done;
  let last = Array.make n (-1) in
  for k = 0 to n - 1 do
    if keep.(k) then
      for i = 0 to 2 do
        let j = d.((3 * k) + i) in
        if j >= 0 && last.(j) < k then last.(j) <- k
      done
  done;
  let free = ref [] and next = ref 0 in
  let alloc () =
    match !free with
    | s :: r -> free := r; s
    | [] -> let s = !next in incr next; s
  in
  let slot = Array.make n (-1) in
  let oc = ref stdout and lines = ref 0 in
  let line s = output_string !oc s; output_char !oc '\n'; incr lines in
  let quote s =
    let q = Buffer.create (String.length s + 2) in
    Buffer.add_char q '"';
    String.iter (fun c -> if c = '"' || c = '\\' then Buffer.add_char q '\\'; Buffer.add_char q c) s;
    Buffer.add_char q '"';
    Buffer.contents q
  in
  let num k = line (string_of_int k) in
  let table : (key, int) Hashtbl.t = Hashtbl.create 1000000 in
  let share k emit =
    match Hashtbl.find_opt table k with
    | Some s -> s
    | None ->
        emit ();
        let s = alloc () in
        num s; line "def"; line "pop";
        Hashtbl.add table k s;
        s
  in
  let push s = num s; line "ref" in
  let list f l = List.iter f l; line "nil"; List.iter (fun _ -> line "cons") l in
  let rec ty t =
    match t with
    | Tyvar v -> share (Tv v) (fun () -> line (quote v); line "varType")
    | Tyapp (op, args) ->
        let ids = List.map ty args in
        share (Ta (op, ids)) (fun () -> line (quote op); line "typeOp"; list push ids; line "opType")
  in
  let var v =
    match v with
    | Var (x, a) ->
        let i = ty a in
        share (V (x, i)) (fun () -> line (quote x); push i; line "var")
    | _ -> failwith "var"
  in
  let rec tm t =
    match t with
    | Var _ -> let v = var t in share (Vt v) (fun () -> push v; line "varTerm")
    | Const (c, a) ->
        let i = ty a in
        share (C (c, i)) (fun () -> line (quote c); line "const"; push i; line "constTerm")
    | Comb (f, x) ->
        let a = tm f in
        let b = tm x in
        share (A (a, b)) (fun () -> push a; push b; line "appTerm")
    | Abs (v, body) ->
        let a = var v in
        let b = tm body in
        share (L (a, b)) (fun () -> push a; push b; line "absTerm")
  in
  let ptm t = push (tm t) and pvar v = push (var v) and pty t = push (ty t) in
  let steps = ref 0 in
  let rest = ref [] in
  let thm k j =
    (match !rest with _ :: r -> rest := r | [] -> ());
    let s = slot.(j) in
    if s < 0 then failwith (Printf.sprintf "step %d needs %d which was not kept" k j);
    num s;
    if last.(j) = k && not (MapInt.mem j names) && not (List.mem j !rest) then begin
      line "remove"; free := s :: !free; slot.(j) <- -1
    end else line "ref"
  in
  let store k =
    if last.(k) > k || MapInt.mem k names then begin
      let s = alloc () in
      num s; line "def"; slot.(k) <- s
    end;
    line "pop"
  in
  let files = ref [] in
  let marks = ref marks in
  let opened = ref "" in
  let start name =
    if !opened <> "" then close_out !oc;
    let base = String.map (fun c -> if c = '/' then '_' else c) name in
    let file = Printf.sprintf "%02d_%s.art" (List.length !files) (Filename.remove_extension base) in
    files := (file, name) :: !files;
    oc := open_out (Filename.concat dir file);
    opened := name;
    line "6"; line "version";
    line (quote ("pel.file." ^ name)); line "pragma"
  in
  let named = ref 0 and refused = ref [] in
  each_proof b (fun k (Proof (th, c)) ->
      let rec seg () =
        match !marks with
        | (_, m) :: r when k > m -> marks := r; seg ()
        | (f, _) :: _ -> if !opened <> f then start f
        | [] -> if !opened <> "rest" then start "rest"
      in
      seg ();
      if keep.(k) then begin
        incr steps;
        rest := deps c;
        (match c with
        | Prefl t -> ptm t; line "refl"
        | Ptrans (i, j) -> thm k i; thm k j; line "trans"
        | Pmkcomb (i, j) -> thm k i; thm k j; line "appThm"
        | Pabs (i, v) -> pvar v; thm k i; line "absThm"
        | Pbeta t -> ptm t; line "betaConv"
        | Passume t -> ptm t; line "assume"
        | Peqmp (i, j) -> thm k i; thm k j; line "eqMp"
        | Pdeduct (i, j) -> thm k i; thm k j; line "deductAntisym"
        | Pinst (i, s) ->
            let s = List.map (fun (t, v) -> (var v, tm t)) s in
            line "nil";
            list (fun (v, t) -> push v; push t; line "nil"; line "cons"; line "cons") s;
            line "nil"; line "cons"; line "cons";
            thm k i; line "subst"
        | Pinstt (i, s) ->
            let s = List.map (fun (t, v) -> match v with Tyvar x -> (x, ty t) | _ -> failwith "instt") s in
            list (fun (x, t) -> line (quote x); push t; line "nil"; line "cons"; line "cons") s;
            line "nil"; line "nil"; line "cons"; line "cons";
            thm k i; line "subst"
        | Paxiom t -> line "nil"; ptm t; line "axiom"
        | Pdef (t, name, _) ->
            (match t with
            | Comb (Comb (_, _), r) -> line (quote name); ptm r; line "defineConst"
            | _ -> failwith "def")
        | Pdeft (i, _, _, _) ->
            let names =
              match concl th with
              | Comb (Comb (_, Comb (Const (abs, _), Comb (Const (rep, rty), _))), _) -> Some (abs, rep, rty, 0)
              | Comb (_, Comb (Comb (_, Comb (Const (rep, rty), Comb (Const (abs, _), _))), _)) -> Some (abs, rep, rty, 1)
              | _ -> None
            in
            (match names with
            | Some (abs, rep, Tyapp ("fun", [ Tyapp (tyname, _); _ ]), which) ->
                line (quote tyname); line (quote abs); line (quote rep);
                thm k i; num which; line "typeDef"
            | _ -> failwith "typedef shape")
        | Ptruth -> line "truth"
        | Pconj (i, j) -> thm k i; thm k j; line "conj"
        | Pconjunct1 i -> thm k i; line "conjunct1"
        | Pconjunct2 i -> thm k i; line "conjunct2"
        | Pmp (i, j) -> thm k i; thm k j; line "mp"
        | Pdisch (t, i) -> ptm t; thm k i; line "disch"
        | Pspec (t, i) -> ptm t; thm k i; line "spec"
        | Pgen (x, i) -> pvar x; thm k i; line "gen"
        | Pexists (p, t, i) -> ptm p; ptm t; thm k i; line "exists"
        | Pchoose (v, i, j) -> pvar v; thm k i; thm k j; line "choose"
        | Pdisj1 (t, i) -> ptm t; thm k i; line "disj1"
        | Pdisj2 (t, i) -> ptm t; thm k i; line "disj2"
        | Pdisj_cases (i, j, l) -> thm k i; thm k j; thm k l; line "disjCases"
        | Psym i -> thm k i; line "sym");
        (match c with
        | Pdef _ -> store k; line "pop"
        | _ -> store k);
        let emit k th =
          match MapInt.find_opt k names with
          | Some name ->
              if hyp th <> [] then refused := (name, "hypotheses") :: !refused
              else begin
                incr named;
                let p = tm (concl th) in
                num slot.(k); line "ref";
                line (quote ("pel.name." ^ name)); line "pragma";
                line "nil"; push p; line "thm"
              end
          | None -> ()
        in
        emit k th
      end);
  if !opened <> "" then close_out !oc;
  let lc = open_out (Filename.concat dir "all.list") in
  List.iter (fun (f, name) -> Printf.fprintf lc "%s %s\n" f name) (List.rev !files);
  close_out lc;
  Printf.printf "%d steps, %d kept, %d named theorems written, %d slots, %d lines\n" n !steps !named !next !lines;
  List.iter (fun (nm, why) -> Printf.printf "refused %s: %s\n" nm why) !refused
