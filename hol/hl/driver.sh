#!/bin/sh
set -e
last=$1
shift
sed 's/loads "hol_lib.ml"/loads "pel_lib.ml"/' hol.ml > pel_hol.ml
awk -v last="$last" '
  /^loads "/ {
    f = $2; gsub(/"|;;/, "", f)
    if (stop) next
    print
    if (f == "fusion.ml") {
      print "let pel_marks = Stdlib.open_out \"pel.marks\";;"
      print "let pel_mark f = Printf.fprintf pel_marks \"%s %d\\n%!\" f (index_of (REFL (mk_var(\"pel_mark\",bool_ty))));;"
    }
    if (seen_fusion) print "pel_mark \"" f "\";;"
    if (f == "fusion.ml") { seen_fusion = 1; print "pel_mark \"fusion.ml\";;" }
    if (f == last) stop = 1
    next
  }
  { if (!stop) print }
' hol_lib.ml > pel_lib.ml
for f in "$@"; do
  printf 'loads "%s";;\npel_mark "%s";;\n' "$f" "$f" >> pel_lib.ml
done
