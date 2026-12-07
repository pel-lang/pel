#!/bin/sh
set -e
HOL_LIGHT=37af947830f04a0dbd68b141b8148b63ae7c313c
HOL2DK=d8654691b7064db548c8f56c75edf67c09ef59d8
export DEBIAN_FRONTEND=noninteractive
apt-get update -qq
apt-get install -y -qq ocaml ocaml-findlib camlp5 libnum-ocaml-dev libzarith-ocaml-dev libcamlp-streams-ocaml-dev ocaml-dune git make curl ca-certificates time > /dev/null
dpkg-query -W ocaml camlp5 ocaml-dune libnum-ocaml-dev libzarith-ocaml-dev libcamlp-streams-ocaml-dev > /work/versions.txt
cd /work
rm -rf hol-light hol2dk xart art
git clone -q https://github.com/jrh13/hol-light.git
git clone -q https://github.com/Deducteam/hol2dk.git
git -C hol-light checkout -q $HOL_LIGHT
git -C hol2dk checkout -q $HOL2DK
echo "hol-light $(git -C hol-light rev-parse HEAD)" >> versions.txt
echo "hol2dk $(git -C hol2dk rev-parse HEAD)" >> versions.txt
make -C hol-light > hol-light-make.log 2>&1
cd hol2dk
sed -i -e 's/(lang dune 3.18)/(lang dune 3.14)/' -e '/maintenance_intent/d' dune-project
dune build 2> dune.log
cd ../hol-light
export HOL2DK_DIR=/work/hol2dk HOLLIGHT_DIR=/work/hol-light
PATH=/work/hol2dk/_build/default:$PATH
ln -sf main.exe /work/hol2dk/_build/default/hol2dk
/work/hol2dk/patch
sh /pel/driver.sh define.ml Library/words.ml
/usr/bin/time -v hol2dk dump-simp-before-hol pel_hol.ml > /work/dump.log 2>&1
mkdir -p /work/xart /work/art
cp /work/hol2dk/lib.ml /work/hol2dk/fusion.ml /work/hol2dk/xprelude.ml /pel/xart.ml /work/xart/
printf '(lang dune 3.14)\n' > /work/xart/dune-project
printf '(executable (name xart) (flags (:standard -w -a)) (libraries str unix))\n' > /work/xart/dune
(cd /work/xart && dune build 2> dune.log)
/usr/bin/time -v /work/xart/_build/default/xart.exe pel_hol pel.marks /work/art > /work/xart.log 2>&1
cd /work/art
awk '{print} $2=="arith.ml"{exit}' all.list > upto_arith.list
sha256sum *.art > SHA256SUMS
cat /work/versions.txt
tail -1 /work/xart.log
