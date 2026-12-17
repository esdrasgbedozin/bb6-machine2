#!/bin/sh
# Build everything from scratch (Rocq/Coq 8.20.1). Set COQC to override the compiler, e.g.
#   COQC="opam exec --switch=myswitch -- coqc" ./build.sh
set -e
cd "$(dirname "$0")"
COQC=${COQC:-coqc}
# 1. The part of busycoq (git submodule, pinned commit) that the development uses.
( cd ../busycoq/verify
  for f in LibTactics Helper Eqb HashTable TM Compute Flip Permute Pigeonhole Enumerate Individual BB62 Individual62 RWLAcc RWLAcc62 FastRev ES_v3; do
    $COQC -Q . BusyCoq $f.v
  done )
# 2. The machine 2 development, in dependency order; Axiomes.v prints the assumptions of every statement.
for f in Defs Regles Moule Fermeture E2 Plongee Niveau Fond Jonction JonctionMoule JonctionBalayee Collision6 PM F19 F19Vide Table11 F1010 FermeturePM DefsK FermetureK PlongeeK CorollairesK FondReel FondReel2 FondReel3 Phi ReveilF9 ReveilGeneral Budget ReveilIrregulier BudgetPetit VestigeF8 CoucheJeune Assemblage PhiObstacle Passage CtxHistoire CtxNaissance LoiMauvais DebutMotif LoiZeros LoiZerosBudget LoiZeros2 LoiZeros3 Naissance2310 Axiomes; do
  $COQC -Q ../busycoq/verify BusyCoq -Q . Machine2 $f.v
done
