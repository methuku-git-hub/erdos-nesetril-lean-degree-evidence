module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayDegreeMaskMoves.Rows13632
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P022
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037
public import ENReplay.Keys.P051
public import ENReplay.Keys.P056
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P069
public import ENReplay.Keys.P070
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063
public import ENReplay.Keys.P058
public import ENReplay.Keys.P066
public import ENReplay.Keys.P071

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows13760

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11776 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (171433) 67108864, degreeTerms% "11776 1;11778 -1;30638 -1;35775 -1;35778 -1;36417 -1;36019 -1;36455 -1;36461 -1;36693 -1;34402 -2;42343 -2;42354 -2;43089 -2;42937 -2;43130 -2;43135 -2;43389 -2;36685 -1;43373 -1;43380 -1;43528 -1;43540 -1;43554 -1;43558 -1;43592 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11778 B13632.214;30638 B13632.232;35775 B13632.186;35778 B13632.233;36417 B13632.187;36019 B13632.217;36455 B13632.188;36461 B13632.218;36693 B13632.189;34402 B13632.234;42343 B13632.194;42354 B13632.235;43089 B13632.195;42937 B13632.221;43130 B13632.196;43135 B13632.222;43389 B13632.197;34402 B13632.236;42343 B13632.202;42354 B13632.237;43089 B13632.203;42937 B13632.225;43130 B13632.204;43135 B13632.226;43389 B13632.205;36685 B13632.238;43373 B13632.210;43380 B13632.239;43528 B13632.211;43540 B13632.229;43554 B13632.212;43558 B13632.230;43592 B13632.213"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11776 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (136803) 33554432, degreeTerms% "11776 1;11777 -1;30654 -1;35777 -1;35779 -1;36419 -1;36020 -1;36457 -1;36462 -1;36694 -1;34402 -1;42343 -1;42354 -1;43089 -1;42937 -1;43130 -1;43135 -1;43389 -1;34418 -1;42375 -1;42381 -1;43090 -1;42938 -1;43131 -1;43136 -1;43390 -1;36685 -1;43373 -1;43380 -1;43528 -1;43540 -1;43554 -1;43558 -1;43592 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11777 B13632.244;30654 B13632.245;35777 B13632.190;35779 B13632.241;36419 B13632.191;36020 B13632.219;36457 B13632.192;36462 B13632.220;36694 B13632.193;34402 B13632.234;42343 B13632.194;42354 B13632.235;43089 B13632.195;42937 B13632.221;43130 B13632.196;43135 B13632.222;43389 B13632.197;34418 B13632.246;42375 B13632.206;42381 B13632.243;43090 B13632.207;42938 B13632.227;43131 B13632.208;43136 B13632.228;43390 B13632.209;36685 B13632.238;43373 B13632.210;43380 B13632.239;43528 B13632.211;43540 B13632.229;43554 B13632.212;43558 B13632.230;43592 B13632.213"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (136803) 33554432, degreeTerms% "11776 1;11777 -1;30654 -1;35777 -1;35779 -1;36419 -1;36020 -1;36457 -1;36462 -1;36694 -1;34402 -1;42343 -1;42354 -1;43089 -1;42937 -1;43130 -1;43135 -1;43389 -1;34418 -1;42375 -1;42381 -1;43090 -1;42938 -1;43131 -1;43136 -1;43390 -1;36685 -1;43373 -1;43380 -1;43528 -1;43540 -1;43554 -1;43558 -1;43592 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11782 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (351873) 67108864, degreeTerms% "11782 1;11786 -1;20897 -1;21402 -1;21419 -1;21528 -1;35780 -1;36420 -1;36458 -1;36695 -1;35781 -2;36421 -2;36460 -2;36696 -2;42363 -2;43091 -2;43133 -2;43392 -2;42382 -1;43092 -1;43134 -1;43393 -1;43384 -1;43530 -1;43557 -1;43593 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11786 B13632.181;20897 B13632.182;21402 B13632.183;21419 B13632.184;21528 B13632.185;35780 B13632.186;36420 B13632.187;36458 B13632.188;36695 B13632.189;35781 B13632.190;36421 B13632.191;36460 B13632.192;36696 B13632.193;42363 B13632.194;43091 B13632.195;43133 B13632.196;43392 B13632.197;35781 B13632.198;36421 B13632.199;36460 B13632.200;36696 B13632.201;42363 B13632.202;43091 B13632.203;43133 B13632.204;43392 B13632.205;42382 B13632.206;43092 B13632.207;43134 B13632.208;43393 B13632.209;43384 B13632.210;43530 B13632.211;43557 B13632.212;43593 B13632.213"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (351873) 67108864, degreeTerms% "11782 1;11786 -1;20897 -1;21402 -1;21419 -1;21528 -1;35780 -1;36420 -1;36458 -1;36695 -1;35781 -2;36421 -2;36460 -2;36696 -2;42363 -2;43091 -2;43133 -2;43392 -2;42382 -1;43092 -1;43134 -1;43393 -1;43384 -1;43530 -1;43557 -1;43593 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11782 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (24381) 8388608, degreeTerms% "11782 1;11785 -1;21029 -1;21419 -2;21528 -1;36001 -1;36458 -2;36695 -1;36013 -2;36460 -4;36696 -2;42925 -2;43133 -4;43392 -2;42932 -1;43134 -2;43393 -1;43542 -1;43557 -2;43593 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11785 B13632.214;21029 B13632.215;21419 B13632.184;21419 B13632.216;21528 B13632.185;36001 B13632.217;36458 B13632.188;36458 B13632.218;36695 B13632.189;36013 B13632.219;36460 B13632.192;36460 B13632.220;36696 B13632.193;42925 B13632.221;43133 B13632.196;43133 B13632.222;43392 B13632.197;36013 B13632.223;36460 B13632.200;36460 B13632.224;36696 B13632.201;42925 B13632.225;43133 B13632.204;43133 B13632.226;43392 B13632.205;42932 B13632.227;43134 B13632.208;43134 B13632.228;43393 B13632.209;43542 B13632.229;43557 B13632.212;43557 B13632.230;43593 B13632.213"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11782 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-137917) 67108864, degreeTerms% "11782 1;11784 -1;30643 -1;35780 -2;36420 -1;36001 -1;36458 -2;36695 -1;34409 -2;42363 -4;43091 -2;42925 -2;43133 -4;43392 -2;36690 -1;43384 -2;43530 -1;43542 -1;43557 -2;43593 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11784 B13632.214;30643 B13632.232;35780 B13632.186;35780 B13632.233;36420 B13632.187;36001 B13632.217;36458 B13632.188;36458 B13632.218;36695 B13632.189;34409 B13632.234;42363 B13632.194;42363 B13632.235;43091 B13632.195;42925 B13632.221;43133 B13632.196;43133 B13632.222;43392 B13632.197;34409 B13632.236;42363 B13632.202;42363 B13632.237;43091 B13632.203;42925 B13632.225;43133 B13632.204;43133 B13632.226;43392 B13632.205;36690 B13632.238;43384 B13632.210;43384 B13632.239;43530 B13632.211;43542 B13632.229;43557 B13632.212;43557 B13632.230;43593 B13632.213"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11782 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-237353) 16777216, degreeTerms% "11782 1;11783 -1;30657 -1;35781 -2;36421 -1;36013 -1;36460 -2;36696 -1;34409 -1;42363 -2;43091 -1;42925 -1;43133 -2;43392 -1;34420 -1;42382 -2;43092 -1;42932 -1;43134 -2;43393 -1;36690 -1;43384 -2;43530 -1;43542 -1;43557 -2;43593 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11783 B13632.244;30657 B13632.245;35781 B13632.190;35781 B13632.241;36421 B13632.191;36013 B13632.219;36460 B13632.192;36460 B13632.220;36696 B13632.193;34409 B13632.234;42363 B13632.194;42363 B13632.235;43091 B13632.195;42925 B13632.221;43133 B13632.196;43133 B13632.222;43392 B13632.197;34420 B13632.246;42382 B13632.206;42382 B13632.243;43092 B13632.207;42932 B13632.227;43134 B13632.208;43134 B13632.228;43393 B13632.209;36690 B13632.238;43384 B13632.210;43384 B13632.239;43530 B13632.211;43542 B13632.229;43557 B13632.212;43557 B13632.230;43593 B13632.213"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-237353) 16777216, degreeTerms% "11782 1;11783 -1;30657 -1;35781 -2;36421 -1;36013 -1;36460 -2;36696 -1;34409 -1;42363 -2;43091 -1;42925 -1;43133 -2;43392 -1;34420 -1;42382 -2;43092 -1;42932 -1;43134 -2;43393 -1;36690 -1;43384 -2;43530 -1;43542 -1;43557 -2;43593 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11787 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (3653199) 67108864, degreeTerms% "11787 1;11792 -1;20898 -1;21403 -1;21422 -1;21529 -1;35783 -1;36423 -1;36464 -1;36698 -1;35798 -2;36439 -2;36481 -2;36708 -2;42334 -2;43103 -2;43147 -2;43405 -2;42374 -1;43114 -1;43159 -1;43417 -1;43367 -1;43531 -1;43559 -1;43594 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11792 B13632.214;20898 B13632.182;21403 B13632.183;21422 B13632.184;21529 B13632.185;35783 B13632.186;36423 B13632.187;36464 B13632.188;36698 B13632.189;35798 B13632.190;36439 B13632.191;36481 B13632.192;36708 B13632.193;42334 B13632.194;43103 B13632.195;43147 B13632.196;43405 B13632.197;35798 B13632.198;36439 B13632.199;36481 B13632.200;36708 B13632.201;42334 B13632.202;43103 B13632.203;43147 B13632.204;43405 B13632.205;42374 B13632.206;43114 B13632.207;43159 B13632.208;43417 B13632.209;43367 B13632.210;43531 B13632.211;43559 B13632.212;43594 B13632.213"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11787 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (921601) 67108864, degreeTerms% "11787 1;11791 -1;20908 -1;21403 -1;21441 -1;21529 -1;35807 -1;36423 -1;36508 -1;36698 -1;35812 -2;36439 -2;36511 -2;36708 -2;42347 -2;43103 -2;43184 -2;43405 -2;42386 -1;43114 -1;43189 -1;43417 -1;43374 -1;43531 -1;43567 -1;43594 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11791 B13632.214;20908 B13632.240;21403 B13632.183;21441 B13632.216;21529 B13632.185;35807 B13632.233;36423 B13632.187;36508 B13632.218;36698 B13632.189;35812 B13632.241;36439 B13632.191;36511 B13632.220;36708 B13632.193;42347 B13632.235;43103 B13632.195;43184 B13632.222;43405 B13632.197;35812 B13632.242;36439 B13632.199;36511 B13632.224;36708 B13632.201;42347 B13632.237;43103 B13632.203;43184 B13632.226;43405 B13632.205;42386 B13632.243;43114 B13632.207;43189 B13632.228;43417 B13632.209;43374 B13632.239;43531 B13632.211;43567 B13632.247;43594 B13632.213"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11787 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-759549) 67108864, degreeTerms% "11787 1;11790 -1;21037 -1;21422 -1;21441 -1;21529 -1;36022 -1;36464 -1;36508 -1;36698 -1;36027 -2;36481 -2;36511 -2;36708 -2;42940 -2;43147 -2;43184 -2;43405 -2;42948 -1;43159 -1;43189 -1;43417 -1;43543 -1;43559 -1;43567 -1;43594 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11790 B13632.214;21037 B13632.215;21422 B13632.184;21441 B13632.216;21529 B13632.185;36022 B13632.217;36464 B13632.188;36508 B13632.218;36698 B13632.189;36027 B13632.219;36481 B13632.192;36511 B13632.220;36708 B13632.193;42940 B13632.221;43147 B13632.196;43184 B13632.222;43405 B13632.197;36027 B13632.223;36481 B13632.200;36511 B13632.224;36708 B13632.201;42940 B13632.225;43147 B13632.204;43184 B13632.226;43405 B13632.205;42948 B13632.227;43159 B13632.208;43189 B13632.228;43417 B13632.209;43543 B13632.229;43559 B13632.212;43567 B13632.247;43594 B13632.213"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11787 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-224871) 33554432, degreeTerms% "11787 1;11789 -1;30631 -1;35783 -1;35807 -1;36423 -1;36022 -1;36464 -1;36508 -1;36698 -1;34391 -2;42334 -2;42347 -2;43103 -2;42940 -2;43147 -2;43184 -2;43405 -2;36679 -1;43367 -1;43374 -1;43531 -1;43543 -1;43559 -1;43567 -1;43594 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11789 B13632.214;30631 B13632.232;35783 B13632.186;35807 B13632.233;36423 B13632.187;36022 B13632.217;36464 B13632.188;36508 B13632.218;36698 B13632.189;34391 B13632.234;42334 B13632.194;42347 B13632.235;43103 B13632.195;42940 B13632.221;43147 B13632.196;43184 B13632.222;43405 B13632.197;34391 B13632.236;42334 B13632.202;42347 B13632.237;43103 B13632.203;42940 B13632.225;43147 B13632.204;43184 B13632.226;43405 B13632.205;36679 B13632.238;43367 B13632.210;43374 B13632.239;43531 B13632.211;43543 B13632.229;43559 B13632.212;43567 B13632.247;43594 B13632.213"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11787 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-384993) 67108864, degreeTerms% "11787 1;11788 -1;30648 -1;35798 -1;35812 -1;36439 -1;36027 -1;36481 -1;36511 -1;36708 -1;34391 -1;42334 -1;42347 -1;43103 -1;42940 -1;43147 -1;43184 -1;43405 -1;34415 -1;42374 -1;42386 -1;43114 -1;42948 -1;43159 -1;43189 -1;43417 -1;36679 -1;43367 -1;43374 -1;43531 -1;43543 -1;43559 -1;43567 -1;43594 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11788 B13632.244;30648 B13632.245;35798 B13632.190;35812 B13632.241;36439 B13632.191;36027 B13632.219;36481 B13632.192;36511 B13632.220;36708 B13632.193;34391 B13632.234;42334 B13632.194;42347 B13632.235;43103 B13632.195;42940 B13632.221;43147 B13632.196;43184 B13632.222;43405 B13632.197;34415 B13632.246;42374 B13632.206;42386 B13632.243;43114 B13632.207;42948 B13632.227;43159 B13632.208;43189 B13632.228;43417 B13632.209;36679 B13632.238;43367 B13632.210;43374 B13632.239;43531 B13632.211;43543 B13632.229;43559 B13632.212;43567 B13632.247;43594 B13632.213"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-384993) 67108864, degreeTerms% "11787 1;11788 -1;30648 -1;35798 -1;35812 -1;36439 -1;36027 -1;36481 -1;36511 -1;36708 -1;34391 -1;42334 -1;42347 -1;43103 -1;42940 -1;43147 -1;43184 -1;43405 -1;34415 -1;42374 -1;42386 -1;43114 -1;42948 -1;43159 -1;43189 -1;43417 -1;36679 -1;43367 -1;43374 -1;43531 -1;43543 -1;43559 -1;43567 -1;43594 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11793 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (3022823) 67108864, degreeTerms% "11793 1;11798 -1;20899 -1;21404 -1;21423 -1;21530 -1;35785 -2;36425 -2;36466 -2;36700 -2;42338 -1;43104 -1;43148 -1;43406 -1;35799 -1;36440 -1;36482 -1;36709 -1;42342 -2;43105 -2;43149 -2;43407 -2;43370 -1;43532 -1;43560 -1;43595 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11798 B13632.214;20899 B13632.182;21404 B13632.183;21423 B13632.184;21530 B13632.185;35785 B13632.186;36425 B13632.187;36466 B13632.188;36700 B13632.189;35785 B13632.190;36425 B13632.191;36466 B13632.192;36700 B13632.193;42338 B13632.194;43104 B13632.195;43148 B13632.196;43406 B13632.197;35799 B13632.198;36440 B13632.199;36482 B13632.200;36709 B13632.201;42342 B13632.202;43105 B13632.203;43149 B13632.204;43407 B13632.205;42342 B13632.206;43105 B13632.207;43149 B13632.208;43407 B13632.209;43370 B13632.210;43532 B13632.211;43560 B13632.212;43595 B13632.213"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows13760
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13776

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11793 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (433435) 67108864, degreeTerms% "11793 1;11797 -1;20909 -1;21404 -1;21442 -1;21530 -1;35808 -2;36425 -2;36509 -2;36700 -2;42350 -1;43104 -1;43185 -1;43406 -1;35813 -1;36440 -1;36512 -1;36709 -1;42356 -2;43105 -2;43186 -2;43407 -2;43377 -1;43532 -1;43568 -1;43595 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11797 B13632.214;20909 B13632.240;21404 B13632.183;21442 B13632.216;21530 B13632.185;35808 B13632.233;36425 B13632.187;36509 B13632.218;36700 B13632.189;35808 B13632.241;36425 B13632.191;36509 B13632.220;36700 B13632.193;42350 B13632.235;43104 B13632.195;43185 B13632.222;43406 B13632.197;35813 B13632.242;36440 B13632.199;36512 B13632.224;36709 B13632.201;42356 B13632.237;43105 B13632.203;43186 B13632.226;43407 B13632.205;42356 B13632.243;43105 B13632.207;43186 B13632.228;43407 B13632.209;43377 B13632.239;43532 B13632.211;43568 B13632.247;43595 B13632.213"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11793 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-53751) 8388608, degreeTerms% "11793 1;11796 -1;21038 -1;21423 -1;21442 -1;21530 -1;36023 -2;36466 -2;36509 -2;36700 -2;42941 -1;43148 -1;43185 -1;43406 -1;36028 -1;36482 -1;36512 -1;36709 -1;42942 -2;43149 -2;43186 -2;43407 -2;43544 -1;43560 -1;43568 -1;43595 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11796 B13632.214;21038 B13632.215;21423 B13632.184;21442 B13632.216;21530 B13632.185;36023 B13632.217;36466 B13632.188;36509 B13632.218;36700 B13632.189;36023 B13632.219;36466 B13632.192;36509 B13632.220;36700 B13632.193;42941 B13632.221;43148 B13632.196;43185 B13632.222;43406 B13632.197;36028 B13632.223;36482 B13632.200;36512 B13632.224;36709 B13632.201;42942 B13632.225;43149 B13632.204;43186 B13632.226;43407 B13632.205;42942 B13632.227;43149 B13632.208;43186 B13632.228;43407 B13632.209;43544 B13632.229;43560 B13632.212;43568 B13632.247;43595 B13632.213"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11793 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (233917) 33554432, degreeTerms% "11793 1;11795 -1;30635 -1;35785 -1;35808 -1;36425 -1;36023 -1;36466 -1;36509 -1;36700 -1;34395 -1;42338 -1;42350 -1;43104 -1;42941 -1;43148 -1;43185 -1;43406 -1;34399 -1;42342 -1;42356 -1;43105 -1;42942 -1;43149 -1;43186 -1;43407 -1;36682 -1;43370 -1;43377 -1;43532 -1;43544 -1;43560 -1;43568 -1;43595 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11795 B13632.248;30635 B13632.232;35785 B13632.186;35808 B13632.233;36425 B13632.187;36023 B13632.217;36466 B13632.188;36509 B13632.218;36700 B13632.189;34395 B13632.234;42338 B13632.194;42350 B13632.235;43104 B13632.195;42941 B13632.221;43148 B13632.196;43185 B13632.222;43406 B13632.197;34399 B13632.236;42342 B13632.202;42356 B13632.237;43105 B13632.203;42942 B13632.225;43149 B13632.204;43186 B13632.226;43407 B13632.205;36682 B13632.238;43370 B13632.210;43377 B13632.239;43532 B13632.211;43544 B13632.229;43560 B13632.212;43568 B13632.247;43595 B13632.213"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (233917) 33554432, degreeTerms% "11793 1;11795 -1;30635 -1;35785 -1;35808 -1;36425 -1;36023 -1;36466 -1;36509 -1;36700 -1;34395 -1;42338 -1;42350 -1;43104 -1;42941 -1;43148 -1;43185 -1;43406 -1;34399 -1;42342 -1;42356 -1;43105 -1;42942 -1;43149 -1;43186 -1;43407 -1;36682 -1;43370 -1;43377 -1;43532 -1;43544 -1;43560 -1;43568 -1;43595 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11793 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-115321) 16777216, degreeTerms% "11793 1;11794 -1;30651 -1;35799 -1;35813 -1;36440 -1;36028 -1;36482 -1;36512 -1;36709 -1;34399 -2;42342 -2;42356 -2;43105 -2;42942 -2;43149 -2;43186 -2;43407 -2;36682 -1;43370 -1;43377 -1;43532 -1;43544 -1;43560 -1;43568 -1;43595 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11794 B13632.214;30651 B13632.249;35799 B13632.198;35813 B13632.242;36440 B13632.199;36028 B13632.223;36482 B13632.200;36512 B13632.224;36709 B13632.201;34399 B13632.236;42342 B13632.202;42356 B13632.237;43105 B13632.203;42942 B13632.225;43149 B13632.204;43186 B13632.226;43407 B13632.205;34399 B13632.246;42342 B13632.206;42356 B13632.243;43105 B13632.207;42942 B13632.227;43149 B13632.208;43186 B13632.228;43407 B13632.209;36682 B13632.238;43370 B13632.210;43377 B13632.239;43532 B13632.211;43544 B13632.229;43560 B13632.212;43568 B13632.247;43595 B13632.213"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11799 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (1269385) 67108864, degreeTerms% "11799 1;11803 -1;20901 -1;21406 -1;21428 -1;21531 -1;35786 -1;36426 -1;36470 -1;36701 -1;35801 -2;36441 -2;36488 -2;36710 -2;42335 -2;43106 -2;43154 -2;43408 -2;42377 -1;43115 -1;43164 -1;43418 -1;43368 -1;43533 -1;43565 -1;43596 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11803 B13632.181;20901 B13632.182;21406 B13632.183;21428 B13632.184;21531 B13632.185;35786 B13632.186;36426 B13632.187;36470 B13632.188;36701 B13632.189;35801 B13632.190;36441 B13632.191;36488 B13632.192;36710 B13632.193;42335 B13632.194;43106 B13632.195;43154 B13632.196;43408 B13632.197;35801 B13632.198;36441 B13632.199;36488 B13632.200;36710 B13632.201;42335 B13632.202;43106 B13632.203;43154 B13632.204;43408 B13632.205;42377 B13632.206;43115 B13632.207;43164 B13632.208;43418 B13632.209;43368 B13632.210;43533 B13632.211;43565 B13632.212;43596 B13632.213"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (1269385) 67108864, degreeTerms% "11799 1;11803 -1;20901 -1;21406 -1;21428 -1;21531 -1;35786 -1;36426 -1;36470 -1;36701 -1;35801 -2;36441 -2;36488 -2;36710 -2;42335 -2;43106 -2;43154 -2;43408 -2;42377 -1;43115 -1;43164 -1;43418 -1;43368 -1;43533 -1;43565 -1;43596 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11799 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1962673) 33554432, degreeTerms% "11799 1;11802 -1;21039 -1;21428 -2;21531 -1;36024 -1;36470 -2;36701 -1;36029 -2;36488 -4;36710 -2;42943 -2;43154 -4;43408 -2;42949 -1;43164 -2;43418 -1;43547 -1;43565 -2;43596 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11802 B13632.214;21039 B13632.215;21428 B13632.184;21428 B13632.216;21531 B13632.185;36024 B13632.217;36470 B13632.188;36470 B13632.218;36701 B13632.189;36029 B13632.219;36488 B13632.192;36488 B13632.220;36710 B13632.193;42943 B13632.221;43154 B13632.196;43154 B13632.222;43408 B13632.197;36029 B13632.223;36488 B13632.200;36488 B13632.224;36710 B13632.201;42943 B13632.225;43154 B13632.204;43154 B13632.226;43408 B13632.205;42949 B13632.227;43164 B13632.208;43164 B13632.228;43418 B13632.209;43547 B13632.229;43565 B13632.212;43565 B13632.230;43596 B13632.213"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11799 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1247975) 33554432, degreeTerms% "11799 1;11801 -1;30632 -1;35786 -2;36426 -1;36024 -1;36470 -2;36701 -1;34392 -2;42335 -4;43106 -2;42943 -2;43154 -4;43408 -2;36680 -1;43368 -2;43533 -1;43547 -1;43565 -2;43596 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11801 B13632.214;30632 B13632.232;35786 B13632.186;35786 B13632.233;36426 B13632.187;36024 B13632.217;36470 B13632.188;36470 B13632.218;36701 B13632.189;34392 B13632.234;42335 B13632.194;42335 B13632.235;43106 B13632.195;42943 B13632.221;43154 B13632.196;43154 B13632.222;43408 B13632.197;34392 B13632.236;42335 B13632.202;42335 B13632.237;43106 B13632.203;42943 B13632.225;43154 B13632.204;43154 B13632.226;43408 B13632.205;36680 B13632.238;43368 B13632.210;43368 B13632.239;43533 B13632.211;43547 B13632.229;43565 B13632.212;43565 B13632.230;43596 B13632.213"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11799 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2006087) 33554432, degreeTerms% "11799 1;11800 -1;30649 -1;35801 -2;36441 -1;36029 -1;36488 -2;36710 -1;34392 -1;42335 -2;43106 -1;42943 -1;43154 -2;43408 -1;34416 -1;42377 -2;43115 -1;42949 -1;43164 -2;43418 -1;36680 -1;43368 -2;43533 -1;43547 -1;43565 -2;43596 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11800 B13632.244;30649 B13632.245;35801 B13632.190;35801 B13632.241;36441 B13632.191;36029 B13632.219;36488 B13632.192;36488 B13632.220;36710 B13632.193;34392 B13632.234;42335 B13632.194;42335 B13632.235;43106 B13632.195;42943 B13632.221;43154 B13632.196;43154 B13632.222;43408 B13632.197;34416 B13632.246;42377 B13632.206;42377 B13632.243;43115 B13632.207;42949 B13632.227;43164 B13632.208;43164 B13632.228;43418 B13632.209;36680 B13632.238;43368 B13632.210;43368 B13632.239;43533 B13632.211;43547 B13632.229;43565 B13632.212;43565 B13632.230;43596 B13632.213"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-2006087) 33554432, degreeTerms% "11799 1;11800 -1;30649 -1;35801 -2;36441 -1;36029 -1;36488 -2;36710 -1;34392 -1;42335 -2;43106 -1;42943 -1;43154 -2;43408 -1;34416 -1;42377 -2;43115 -1;42949 -1;43164 -2;43418 -1;36680 -1;43368 -2;43533 -1;43547 -1;43565 -2;43596 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11804 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (1725797) 33554432, degreeTerms% "11804 1;11808 -1;20902 -1;21407 -1;21429 -1;21532 -1;35787 -1;36428 -2;36471 -1;36703 -2;35800 -1;36487 -1;42339 -1;43107 -1;43155 -1;43409 -1;35802 -1;36442 -1;36489 -1;36711 -1;42345 -1;43108 -2;43156 -1;43410 -2;42353 -1;43163 -1;43371 -1;43534 -1;43566 -1;43597 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11808 B13632.250;20902 B13632.182;21407 B13632.183;21429 B13632.184;21532 B13632.185;35787 B13632.186;36428 B13632.187;36471 B13632.188;36703 B13632.189;35800 B13632.190;36428 B13632.251;36487 B13632.192;36703 B13632.252;42339 B13632.194;43107 B13632.195;43155 B13632.196;43409 B13632.197;35802 B13632.198;36442 B13632.199;36489 B13632.200;36711 B13632.201;42345 B13632.202;43108 B13632.203;43156 B13632.204;43410 B13632.205;42353 B13632.206;43108 B13632.253;43163 B13632.208;43410 B13632.254;43371 B13632.210;43534 B13632.211;43566 B13632.212;43597 B13632.213"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11804 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1725797) 33554432, degreeTerms% "11804 1;11808 -1;20902 -1;21407 -1;21429 -1;21532 -1;35800 -1;36428 -2;36487 -1;36703 -2;35787 -1;36471 -1;42339 -1;43107 -1;43155 -1;43409 -1;35802 -1;36442 -1;36489 -1;36711 -1;42353 -1;43108 -2;43163 -1;43410 -2;42345 -1;43156 -1;43371 -1;43534 -1;43566 -1;43597 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11808 B13632.250;20902 B13632.182;21407 B13632.183;21429 B13632.184;21532 B13632.185;35787 B13632.186;36428 B13632.187;36471 B13632.188;36703 B13632.189;35800 B13632.190;36428 B13632.251;36487 B13632.192;36703 B13632.252;42339 B13632.194;43107 B13632.195;43155 B13632.196;43409 B13632.197;35802 B13632.198;36442 B13632.199;36489 B13632.200;36711 B13632.201;42345 B13632.202;43108 B13632.203;43156 B13632.204;43410 B13632.205;42353 B13632.206;43108 B13632.253;43163 B13632.208;43410 B13632.254;43371 B13632.210;43534 B13632.211;43566 B13632.212;43597 B13632.213"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11804 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-4969747) 67108864, degreeTerms% "11804 1;11807 -1;21040 -1;21429 -2;21532 -1;36025 -2;36471 -2;36487 -2;36703 -2;42944 -1;43155 -2;43409 -1;36030 -1;36489 -2;36711 -1;42945 -2;43156 -2;43163 -2;43410 -2;43548 -1;43566 -2;43597 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11807 B13632.214;21040 B13632.215;21429 B13632.184;21429 B13632.255;21532 B13632.185;36025 B13632.217;36471 B13632.188;36487 B13632.218;36703 B13632.189;36025 B13632.256;36487 B13632.192;36471 B13632.220;36703 B13632.252;42944 B13632.221;43155 B13632.196;43155 B13632.257;43409 B13632.197;36030 B13632.223;36489 B13632.200;36489 B13632.258;36711 B13632.201;42945 B13632.225;43156 B13632.204;43163 B13632.226;43410 B13632.205;42945 B13632.259;43163 B13632.208;43156 B13632.228;43410 B13632.254;43548 B13632.229;43566 B13632.212;43566 B13632.260;43597 B13632.213"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11804 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-329097) 67108864, degreeTerms% "11804 1;11806 -1;30636 -1;35787 -1;35800 -1;36428 -1;36025 -1;36471 -1;36487 -1;36703 -1;34396 -1;42339 -2;43107 -1;42944 -1;43155 -2;43409 -1;34400 -1;42345 -1;42353 -1;43108 -1;42945 -1;43156 -1;43163 -1;43410 -1;36683 -1;43371 -2;43534 -1;43548 -1;43566 -2;43597 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11806 B13632.250;30636 B13632.232;35787 B13632.186;35800 B13632.233;36428 B13632.187;36025 B13632.217;36471 B13632.188;36487 B13632.218;36703 B13632.189;34396 B13632.234;42339 B13632.194;42339 B13632.261;43107 B13632.195;42944 B13632.221;43155 B13632.196;43155 B13632.257;43409 B13632.197;34400 B13632.236;42345 B13632.202;42353 B13632.237;43108 B13632.203;42945 B13632.225;43156 B13632.204;43163 B13632.226;43410 B13632.205;36683 B13632.238;43371 B13632.210;43371 B13632.262;43534 B13632.211;43548 B13632.229;43566 B13632.212;43566 B13632.260;43597 B13632.213"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11804 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-329097) 67108864, degreeTerms% "11804 1;11806 -1;30636 -1;35800 -1;35787 -1;36428 -1;36025 -1;36487 -1;36471 -1;36703 -1;34396 -1;42339 -2;43107 -1;42944 -1;43155 -2;43409 -1;34400 -1;42353 -1;42345 -1;43108 -1;42945 -1;43163 -1;43156 -1;43410 -1;36683 -1;43371 -2;43534 -1;43548 -1;43566 -2;43597 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11806 B13632.250;30636 B13632.232;35787 B13632.186;35800 B13632.233;36428 B13632.187;36025 B13632.217;36471 B13632.188;36487 B13632.218;36703 B13632.189;34396 B13632.234;42339 B13632.194;42339 B13632.261;43107 B13632.195;42944 B13632.221;43155 B13632.196;43155 B13632.257;43409 B13632.197;34400 B13632.236;42345 B13632.202;42353 B13632.237;43108 B13632.203;42945 B13632.225;43156 B13632.204;43163 B13632.226;43410 B13632.205;36683 B13632.238;43371 B13632.210;43371 B13632.262;43534 B13632.211;43548 B13632.229;43566 B13632.212;43566 B13632.260;43597 B13632.213"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows13776
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13792

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11804 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3912801) 33554432, degreeTerms% "11804 1;11805 -1;30652 -1;35802 -2;36442 -1;36030 -1;36489 -2;36711 -1;34400 -2;42345 -2;42353 -2;43108 -2;42945 -2;43156 -2;43163 -2;43410 -2;36683 -1;43371 -2;43534 -1;43548 -1;43566 -2;43597 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11805 B13632.214;30652 B13632.249;35802 B13632.198;35802 B13632.263;36442 B13632.199;36030 B13632.223;36489 B13632.200;36489 B13632.258;36711 B13632.201;34400 B13632.236;42345 B13632.202;42353 B13632.237;43108 B13632.203;42945 B13632.225;43156 B13632.204;43163 B13632.226;43410 B13632.205;34400 B13632.264;42353 B13632.206;42345 B13632.243;43108 B13632.253;42945 B13632.259;43163 B13632.208;43156 B13632.228;43410 B13632.254;36683 B13632.238;43371 B13632.210;43371 B13632.262;43534 B13632.211;43548 B13632.229;43566 B13632.212;43566 B13632.260;43597 B13632.213"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11809 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-287689) 67108864, degreeTerms% "11809 1;11814 -1;20903 -1;21409 -1;21425 -1;21533 -1;35788 -1;36429 -1;36467 -1;36704 -1;35804 -2;36444 -2;36485 -2;36713 -2;42336 -2;43109 -2;43151 -2;43412 -2;42378 -1;43117 -1;43162 -1;43421 -1;43369 -1;43535 -1;43563 -1;43598 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11814 B13632.214;20903 B13632.182;21409 B13632.183;21425 B13632.184;21533 B13632.185;35788 B13632.186;36429 B13632.187;36467 B13632.188;36704 B13632.189;35804 B13632.190;36444 B13632.191;36485 B13632.192;36713 B13632.193;42336 B13632.194;43109 B13632.195;43151 B13632.196;43412 B13632.197;35804 B13632.198;36444 B13632.199;36485 B13632.200;36713 B13632.201;42336 B13632.202;43109 B13632.203;43151 B13632.204;43412 B13632.205;42378 B13632.206;43117 B13632.207;43162 B13632.208;43421 B13632.209;43369 B13632.210;43535 B13632.211;43563 B13632.212;43598 B13632.213"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11809 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (188331) 33554432, degreeTerms% "11809 1;11813 -1;20910 -1;21409 -1;21437 -1;21533 -1;35809 -1;36429 -1;36494 -1;36704 -1;35815 -2;36444 -2;36505 -2;36713 -2;42348 -2;43109 -2;43175 -2;43412 -2;42387 -1;43117 -1;43182 -1;43421 -1;43376 -1;43535 -1;43569 -1;43598 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11813 B13632.214;20910 B13632.240;21409 B13632.183;21437 B13632.216;21533 B13632.185;35809 B13632.233;36429 B13632.187;36494 B13632.218;36704 B13632.189;35815 B13632.241;36444 B13632.191;36505 B13632.220;36713 B13632.193;42348 B13632.235;43109 B13632.195;43175 B13632.222;43412 B13632.197;35815 B13632.242;36444 B13632.199;36505 B13632.224;36713 B13632.201;42348 B13632.237;43109 B13632.203;43175 B13632.226;43412 B13632.205;42387 B13632.243;43117 B13632.207;43182 B13632.228;43421 B13632.209;43376 B13632.239;43535 B13632.211;43569 B13632.230;43598 B13632.213"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11809 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-806261) 16777216, degreeTerms% "11809 1;11812 -1;21030 -1;21425 -1;21437 -1;21533 -1;36002 -1;36467 -1;36494 -1;36704 -1;36015 -2;36485 -2;36505 -2;36713 -2;42926 -2;43151 -2;43175 -2;43412 -2;42934 -1;43162 -1;43182 -1;43421 -1;43545 -1;43563 -1;43569 -1;43598 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11812 B13632.214;21030 B13632.215;21425 B13632.184;21437 B13632.216;21533 B13632.185;36002 B13632.217;36467 B13632.188;36494 B13632.218;36704 B13632.189;36015 B13632.219;36485 B13632.192;36505 B13632.220;36713 B13632.193;42926 B13632.221;43151 B13632.196;43175 B13632.222;43412 B13632.197;36015 B13632.223;36485 B13632.200;36505 B13632.224;36713 B13632.201;42926 B13632.225;43151 B13632.204;43175 B13632.226;43412 B13632.205;42934 B13632.227;43162 B13632.208;43182 B13632.228;43421 B13632.209;43545 B13632.265;43563 B13632.212;43569 B13632.230;43598 B13632.213"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11809 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-60751) 2097152, degreeTerms% "11809 1;11811 -1;30633 -1;35788 -1;35809 -1;36429 -1;36002 -1;36467 -1;36494 -1;36704 -1;34393 -2;42336 -2;42348 -2;43109 -2;42926 -2;43151 -2;43175 -2;43412 -2;36681 -1;43369 -1;43376 -1;43535 -1;43545 -1;43563 -1;43569 -1;43598 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11811 B13632.214;30633 B13632.232;35788 B13632.186;35809 B13632.233;36429 B13632.187;36002 B13632.217;36467 B13632.188;36494 B13632.218;36704 B13632.189;34393 B13632.234;42336 B13632.194;42348 B13632.235;43109 B13632.195;42926 B13632.221;43151 B13632.196;43175 B13632.222;43412 B13632.197;34393 B13632.236;42336 B13632.202;42348 B13632.237;43109 B13632.203;42926 B13632.225;43151 B13632.204;43175 B13632.226;43412 B13632.205;36681 B13632.238;43369 B13632.210;43376 B13632.239;43535 B13632.211;43545 B13632.265;43563 B13632.212;43569 B13632.230;43598 B13632.213"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11809 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2450391) 67108864, degreeTerms% "11809 1;11810 -1;30650 -1;35804 -1;35815 -1;36444 -1;36015 -1;36485 -1;36505 -1;36713 -1;34393 -1;42336 -1;42348 -1;43109 -1;42926 -1;43151 -1;43175 -1;43412 -1;34417 -1;42378 -1;42387 -1;43117 -1;42934 -1;43162 -1;43182 -1;43421 -1;36681 -1;43369 -1;43376 -1;43535 -1;43545 -1;43563 -1;43569 -1;43598 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11810 B13632.244;30650 B13632.245;35804 B13632.190;35815 B13632.241;36444 B13632.191;36015 B13632.219;36485 B13632.192;36505 B13632.220;36713 B13632.193;34393 B13632.234;42336 B13632.194;42348 B13632.235;43109 B13632.195;42926 B13632.221;43151 B13632.196;43175 B13632.222;43412 B13632.197;34417 B13632.246;42378 B13632.206;42387 B13632.243;43117 B13632.207;42934 B13632.227;43162 B13632.208;43182 B13632.228;43421 B13632.209;36681 B13632.238;43369 B13632.210;43376 B13632.239;43535 B13632.211;43545 B13632.265;43563 B13632.212;43569 B13632.230;43598 B13632.213"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-2450391) 67108864, degreeTerms% "11809 1;11810 -1;30650 -1;35804 -1;35815 -1;36444 -1;36015 -1;36485 -1;36505 -1;36713 -1;34393 -1;42336 -1;42348 -1;43109 -1;42926 -1;43151 -1;43175 -1;43412 -1;34417 -1;42378 -1;42387 -1;43117 -1;42934 -1;43162 -1;43182 -1;43421 -1;36681 -1;43369 -1;43376 -1;43535 -1;43545 -1;43563 -1;43569 -1;43598 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11815 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (2050413) 33554432, degreeTerms% "11815 1;11821 -1;20904 -1;21410 -1;21426 -1;21534 -1;35789 -1;36430 -1;36469 -1;36706 -1;35803 -1;36443 -1;36483 -1;36712 -1;42340 -1;43110 -1;43152 -1;43413 -1;35805 -1;36445 -1;36486 -1;36714 -1;42346 -1;43111 -1;43153 -1;43414 -1;42362 -1;43116 -1;43161 -1;43420 -1;43372 -1;43536 -1;43564 -1;43599 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11821 B13632.214;20904 B13632.182;21410 B13632.183;21426 B13632.184;21534 B13632.185;35789 B13632.186;36430 B13632.187;36469 B13632.188;36706 B13632.189;35803 B13632.190;36443 B13632.191;36483 B13632.192;36712 B13632.193;42340 B13632.194;43110 B13632.195;43152 B13632.196;43413 B13632.197;35805 B13632.198;36445 B13632.199;36486 B13632.200;36714 B13632.201;42346 B13632.202;43111 B13632.203;43153 B13632.204;43414 B13632.205;42362 B13632.206;43116 B13632.207;43161 B13632.208;43420 B13632.209;43372 B13632.210;43536 B13632.211;43564 B13632.212;43599 B13632.213"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11815 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (137165) 16777216, degreeTerms% "11815 1;11820 -1;20911 -1;21410 -1;21438 -1;21534 -1;35810 -1;36430 -1;36504 -1;36706 -1;35814 -1;36443 -1;36495 -1;36712 -1;42351 -1;43110 -1;43176 -1;43413 -1;35816 -1;36445 -1;36506 -1;36714 -1;42357 -1;43111 -1;43181 -1;43414 -1;42365 -1;43116 -1;43177 -1;43420 -1;43379 -1;43536 -1;43570 -1;43599 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11820 B13632.214;20911 B13632.240;21410 B13632.183;21438 B13632.255;21534 B13632.185;35810 B13632.233;36430 B13632.187;36504 B13632.218;36706 B13632.189;35814 B13632.241;36443 B13632.191;36495 B13632.220;36712 B13632.193;42351 B13632.235;43110 B13632.195;43176 B13632.257;43413 B13632.197;35816 B13632.242;36445 B13632.199;36506 B13632.258;36714 B13632.201;42357 B13632.237;43111 B13632.203;43181 B13632.226;43414 B13632.205;42365 B13632.243;43116 B13632.207;43177 B13632.228;43420 B13632.209;43379 B13632.239;43536 B13632.211;43570 B13632.260;43599 B13632.213"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11815 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-395325) 8388608, degreeTerms% "11815 1;11819 -1;21031 -1;21426 -1;21438 -1;21534 -1;36014 -1;36469 -1;36504 -1;36706 -1;36003 -1;36483 -1;36495 -1;36712 -1;42927 -1;43152 -1;43176 -1;43413 -1;36016 -1;36486 -1;36506 -1;36714 -1;42933 -1;43153 -1;43181 -1;43414 -1;42928 -1;43161 -1;43177 -1;43420 -1;43546 -1;43564 -1;43570 -1;43599 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11819 B13632.214;21031 B13632.266;21426 B13632.184;21438 B13632.255;21534 B13632.185;36014 B13632.217;36469 B13632.188;36504 B13632.218;36706 B13632.189;36003 B13632.219;36483 B13632.192;36495 B13632.220;36712 B13632.193;42927 B13632.267;43152 B13632.196;43176 B13632.257;43413 B13632.197;36016 B13632.268;36486 B13632.200;36506 B13632.258;36714 B13632.201;42933 B13632.225;43153 B13632.204;43181 B13632.226;43414 B13632.205;42928 B13632.227;43161 B13632.208;43177 B13632.228;43420 B13632.209;43546 B13632.269;43564 B13632.212;43570 B13632.260;43599 B13632.213"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11815 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-381195) 33554432, degreeTerms% "11815 1;11818 -1;30637 -1;35789 -1;35810 -1;36430 -1;36014 -1;36469 -1;36504 -1;36706 -1;34397 -1;42340 -1;42351 -1;43110 -1;42927 -1;43152 -1;43176 -1;43413 -1;34401 -1;42346 -1;42357 -1;43111 -1;42933 -1;43153 -1;43181 -1;43414 -1;36684 -1;43372 -1;43379 -1;43536 -1;43546 -1;43564 -1;43570 -1;43599 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11818 B13632.214;30637 B13632.232;35789 B13632.186;35810 B13632.233;36430 B13632.187;36014 B13632.217;36469 B13632.188;36504 B13632.218;36706 B13632.189;34397 B13632.234;42340 B13632.194;42351 B13632.235;43110 B13632.195;42927 B13632.267;43152 B13632.196;43176 B13632.257;43413 B13632.197;34401 B13632.236;42346 B13632.202;42357 B13632.237;43111 B13632.203;42933 B13632.225;43153 B13632.204;43181 B13632.226;43414 B13632.205;36684 B13632.238;43372 B13632.210;43379 B13632.239;43536 B13632.211;43546 B13632.269;43564 B13632.212;43570 B13632.260;43599 B13632.213"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11815 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3071807) 67108864, degreeTerms% "11815 1;11817 -1;30641 -1;35803 -1;35814 -1;36443 -1;36003 -1;36483 -1;36495 -1;36712 -1;34397 -1;42340 -1;42351 -1;43110 -1;42927 -1;43152 -1;43176 -1;43413 -1;34407 -1;42362 -1;42365 -1;43116 -1;42928 -1;43161 -1;43177 -1;43420 -1;36684 -1;43372 -1;43379 -1;43536 -1;43546 -1;43564 -1;43570 -1;43599 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11817 B13632.214;30641 B13632.245;35803 B13632.190;35814 B13632.241;36443 B13632.191;36003 B13632.219;36483 B13632.192;36495 B13632.220;36712 B13632.193;34397 B13632.234;42340 B13632.194;42351 B13632.235;43110 B13632.195;42927 B13632.267;43152 B13632.196;43176 B13632.257;43413 B13632.197;34407 B13632.246;42362 B13632.206;42365 B13632.243;43116 B13632.207;42928 B13632.227;43161 B13632.208;43177 B13632.228;43420 B13632.209;36684 B13632.238;43372 B13632.210;43379 B13632.239;43536 B13632.211;43546 B13632.269;43564 B13632.212;43570 B13632.260;43599 B13632.213"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11815 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-50483) 2097152, degreeTerms% "11815 1;11816 -1;30653 -1;35805 -1;35816 -1;36445 -1;36016 -1;36486 -1;36506 -1;36714 -1;34401 -1;42346 -1;42357 -1;43111 -1;42933 -1;43153 -1;43181 -1;43414 -1;34407 -1;42362 -1;42365 -1;43116 -1;42928 -1;43161 -1;43177 -1;43420 -1;36684 -1;43372 -1;43379 -1;43536 -1;43546 -1;43564 -1;43570 -1;43599 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11816 B13632.214;30653 B13632.249;35805 B13632.198;35816 B13632.242;36445 B13632.199;36016 B13632.268;36486 B13632.200;36506 B13632.258;36714 B13632.201;34401 B13632.236;42346 B13632.202;42357 B13632.237;43111 B13632.203;42933 B13632.225;43153 B13632.204;43181 B13632.226;43414 B13632.205;34407 B13632.246;42362 B13632.206;42365 B13632.243;43116 B13632.207;42928 B13632.227;43161 B13632.208;43177 B13632.228;43420 B13632.209;36684 B13632.238;43372 B13632.210;43379 B13632.239;43536 B13632.211;43546 B13632.269;43564 B13632.212;43570 B13632.260;43599 B13632.213"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11822 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-6323) 16777216, degreeTerms% "11822 1;11826 -1;20912 -1;21414 -1;21434 -1;21535 -1;35818 -1;36447 -1;36491 -1;36716 -1;35821 -2;36450 -2;36502 -2;36720 -2;42358 -2;43119 -2;43172 -2;43427 -2;42388 -1;43124 -1;43180 -1;43432 -1;43382 -1;43537 -1;43567 -1;43600 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11826 B13632.181;20912 B13632.182;21414 B13632.183;21434 B13632.184;21535 B13632.185;35818 B13632.186;36447 B13632.187;36491 B13632.188;36716 B13632.189;35821 B13632.190;36450 B13632.191;36502 B13632.192;36720 B13632.193;42358 B13632.194;43119 B13632.195;43172 B13632.196;43427 B13632.197;35821 B13632.198;36450 B13632.199;36502 B13632.200;36720 B13632.201;42358 B13632.202;43119 B13632.203;43172 B13632.204;43427 B13632.205;42388 B13632.206;43124 B13632.207;43180 B13632.208;43432 B13632.209;43382 B13632.210;43537 B13632.211;43567 B13632.212;43600 B13632.213"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-6323) 16777216, degreeTerms% "11822 1;11826 -1;20912 -1;21414 -1;21434 -1;21535 -1;35818 -1;36447 -1;36491 -1;36716 -1;35821 -2;36450 -2;36502 -2;36720 -2;42358 -2;43119 -2;43172 -2;43427 -2;42388 -1;43124 -1;43180 -1;43432 -1;43382 -1;43537 -1;43567 -1;43600 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11822 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3550727) 33554432, degreeTerms% "11822 1;11825 -1;21026 -1;21434 -2;21535 -1;35998 -1;36491 -2;36716 -1;36011 -2;36502 -4;36720 -2;42922 -2;43172 -4;43427 -2;42931 -1;43180 -2;43432 -1;43543 -1;43567 -2;43600 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11825 B13632.214;21026 B13632.215;21434 B13632.184;21434 B13632.216;21535 B13632.185;35998 B13632.217;36491 B13632.188;36491 B13632.218;36716 B13632.189;36011 B13632.219;36502 B13632.192;36502 B13632.220;36720 B13632.193;42922 B13632.221;43172 B13632.196;43172 B13632.222;43427 B13632.197;36011 B13632.223;36502 B13632.200;36502 B13632.224;36720 B13632.201;42922 B13632.225;43172 B13632.204;43172 B13632.226;43427 B13632.205;42931 B13632.227;43180 B13632.208;43180 B13632.228;43432 B13632.209;43543 B13632.265;43567 B13632.212;43567 B13632.230;43600 B13632.213"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows13792
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13808

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11822 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-4749035) 67108864, degreeTerms% "11822 1;11824 -1;30639 -1;35818 -2;36447 -1;35998 -1;36491 -2;36716 -1;34403 -2;42358 -4;43119 -2;42922 -2;43172 -4;43427 -2;36686 -1;43382 -2;43537 -1;43543 -1;43567 -2;43600 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11824 B13632.214;30639 B13632.232;35818 B13632.186;35818 B13632.233;36447 B13632.187;35998 B13632.217;36491 B13632.188;36491 B13632.218;36716 B13632.189;34403 B13632.234;42358 B13632.194;42358 B13632.235;43119 B13632.195;42922 B13632.221;43172 B13632.196;43172 B13632.222;43427 B13632.197;34403 B13632.236;42358 B13632.202;42358 B13632.237;43119 B13632.203;42922 B13632.225;43172 B13632.204;43172 B13632.226;43427 B13632.205;36686 B13632.238;43382 B13632.210;43382 B13632.239;43537 B13632.211;43543 B13632.265;43567 B13632.212;43567 B13632.230;43600 B13632.213"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11822 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3158049) 67108864, degreeTerms% "11822 1;11823 -1;30655 -1;35821 -2;36450 -1;36011 -1;36502 -2;36720 -1;34403 -1;42358 -2;43119 -1;42922 -1;43172 -2;43427 -1;34419 -1;42388 -2;43124 -1;42931 -1;43180 -2;43432 -1;36686 -1;43382 -2;43537 -1;43543 -1;43567 -2;43600 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11823 B13632.244;30655 B13632.245;35821 B13632.190;35821 B13632.241;36450 B13632.191;36011 B13632.219;36502 B13632.192;36502 B13632.220;36720 B13632.193;34403 B13632.234;42358 B13632.194;42358 B13632.235;43119 B13632.195;42922 B13632.221;43172 B13632.196;43172 B13632.222;43427 B13632.197;34419 B13632.246;42388 B13632.206;42388 B13632.243;43124 B13632.207;42931 B13632.227;43180 B13632.208;43180 B13632.228;43432 B13632.209;36686 B13632.238;43382 B13632.210;43382 B13632.239;43537 B13632.211;43543 B13632.265;43567 B13632.212;43567 B13632.230;43600 B13632.213"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-3158049) 67108864, degreeTerms% "11822 1;11823 -1;30655 -1;35821 -2;36450 -1;36011 -1;36502 -2;36720 -1;34403 -1;42358 -2;43119 -1;42922 -1;43172 -2;43427 -1;34419 -1;42388 -2;43124 -1;42931 -1;43180 -2;43432 -1;36686 -1;43382 -2;43537 -1;43543 -1;43567 -2;43600 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11827 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (146821) 33554432, degreeTerms% "11827 1;11831 -1;20913 -1;21415 -1;21435 -1;21536 -1;35819 -2;36448 -2;36493 -2;36718 -2;42360 -1;43120 -1;43173 -1;43428 -1;35822 -1;36451 -1;36503 -1;36721 -1;42366 -2;43121 -2;43174 -2;43429 -2;43383 -1;43538 -1;43568 -1;43601 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11831 B13632.181;20913 B13632.182;21415 B13632.183;21435 B13632.184;21536 B13632.185;35819 B13632.186;36448 B13632.187;36493 B13632.188;36718 B13632.189;35819 B13632.190;36448 B13632.191;36493 B13632.192;36718 B13632.193;42360 B13632.194;43120 B13632.195;43173 B13632.196;43428 B13632.197;35822 B13632.198;36451 B13632.199;36503 B13632.200;36721 B13632.201;42366 B13632.202;43121 B13632.203;43174 B13632.204;43429 B13632.205;42366 B13632.206;43121 B13632.207;43174 B13632.208;43429 B13632.209;43383 B13632.210;43538 B13632.211;43568 B13632.212;43601 B13632.213"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (146821) 33554432, degreeTerms% "11827 1;11831 -1;20913 -1;21415 -1;21435 -1;21536 -1;35819 -2;36448 -2;36493 -2;36718 -2;42360 -1;43120 -1;43173 -1;43428 -1;35822 -1;36451 -1;36503 -1;36721 -1;42366 -2;43121 -2;43174 -2;43429 -2;43383 -1;43538 -1;43568 -1;43601 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11827 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1488745) 67108864, degreeTerms% "11827 1;11830 -1;21027 -1;21435 -2;21536 -1;36000 -2;36493 -4;36718 -2;42923 -1;43173 -2;43428 -1;36012 -1;36503 -2;36721 -1;42924 -2;43174 -4;43429 -2;43544 -1;43568 -2;43601 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11830 B13632.214;21027 B13632.215;21435 B13632.184;21435 B13632.216;21536 B13632.185;36000 B13632.217;36493 B13632.188;36493 B13632.218;36718 B13632.189;36000 B13632.219;36493 B13632.192;36493 B13632.220;36718 B13632.193;42923 B13632.221;43173 B13632.196;43173 B13632.222;43428 B13632.197;36012 B13632.223;36503 B13632.200;36503 B13632.224;36721 B13632.201;42924 B13632.225;43174 B13632.204;43174 B13632.226;43429 B13632.205;42924 B13632.227;43174 B13632.208;43174 B13632.228;43429 B13632.209;43544 B13632.265;43568 B13632.212;43568 B13632.230;43601 B13632.213"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11827 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1766917) 67108864, degreeTerms% "11827 1;11829 -1;30642 -1;35819 -2;36448 -1;36000 -1;36493 -2;36718 -1;34405 -1;42360 -2;43120 -1;42923 -1;43173 -2;43428 -1;34408 -1;42366 -2;43121 -1;42924 -1;43174 -2;43429 -1;36688 -1;43383 -2;43538 -1;43544 -1;43568 -2;43601 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11829 B13632.248;30642 B13632.232;35819 B13632.186;35819 B13632.233;36448 B13632.187;36000 B13632.217;36493 B13632.188;36493 B13632.218;36718 B13632.189;34405 B13632.234;42360 B13632.194;42360 B13632.235;43120 B13632.195;42923 B13632.221;43173 B13632.196;43173 B13632.222;43428 B13632.197;34408 B13632.236;42366 B13632.202;42366 B13632.237;43121 B13632.203;42924 B13632.225;43174 B13632.204;43174 B13632.226;43429 B13632.205;36688 B13632.238;43383 B13632.210;43383 B13632.239;43538 B13632.211;43544 B13632.265;43568 B13632.212;43568 B13632.230;43601 B13632.213"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1766917) 67108864, degreeTerms% "11827 1;11829 -1;30642 -1;35819 -2;36448 -1;36000 -1;36493 -2;36718 -1;34405 -1;42360 -2;43120 -1;42923 -1;43173 -2;43428 -1;34408 -1;42366 -2;43121 -1;42924 -1;43174 -2;43429 -1;36688 -1;43383 -2;43538 -1;43544 -1;43568 -2;43601 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11827 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-670055) 16777216, degreeTerms% "11827 1;11828 -1;30656 -1;35822 -2;36451 -1;36012 -1;36503 -2;36721 -1;34408 -2;42366 -4;43121 -2;42924 -2;43174 -4;43429 -2;36688 -1;43383 -2;43538 -1;43544 -1;43568 -2;43601 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11828 B13632.214;30656 B13632.249;35822 B13632.198;35822 B13632.242;36451 B13632.199;36012 B13632.223;36503 B13632.200;36503 B13632.224;36721 B13632.201;34408 B13632.236;42366 B13632.202;42366 B13632.237;43121 B13632.203;42924 B13632.225;43174 B13632.204;43174 B13632.226;43429 B13632.205;34408 B13632.246;42366 B13632.206;42366 B13632.243;43121 B13632.207;42924 B13632.227;43174 B13632.208;43174 B13632.228;43429 B13632.209;36688 B13632.238;43383 B13632.210;43383 B13632.239;43538 B13632.211;43544 B13632.265;43568 B13632.212;43568 B13632.230;43601 B13632.213"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11832 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-144793) 16777216, degreeTerms% "11832 1;11836 -1;20914 -1;21443 -1;21450 -1;21537 -1;35825 -3;36515 -3;36526 -3;36724 -3;42872 -3;43193 -3;43204 -3;43436 -3;43518 -1;43571 -1;43579 -1;43617 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11836 B13632.270;20914 B13632.271;21443 B13632.272;21450 B13632.273;21537 B13632.274;35825 B13632.275;36515 B13632.276;36526 B13632.277;36724 B13632.278;35825 B13632.279;36515 B13632.280;36526 B13632.281;36724 B13632.282;42872 B13632.283;43193 B13632.284;43204 B13632.285;43436 B13632.286;35825 B13632.287;36515 B13632.288;36526 B13632.289;36724 B13632.290;42872 B13632.291;43193 B13632.292;43204 B13632.293;43436 B13632.294;42872 B13632.295;43193 B13632.296;43204 B13632.297;43436 B13632.298;43518 B13632.299;43571 B13632.300;43579 B13632.301;43617 B13632.302"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11832 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-653667) 33554432, degreeTerms% "11832 1;11835 -1;21041 -1;21443 -1;21477 -1;21537 -1;36033 -3;36515 -3;36587 -3;36724 -3;42953 -3;43193 -3;43269 -3;43436 -3;43549 -1;43571 -1;43602 -1;43617 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11835 B13632.270;21041 B13632.303;21443 B13632.272;21477 B13632.304;21537 B13632.274;36033 B13632.305;36515 B13632.276;36587 B13632.306;36724 B13632.278;36033 B13632.307;36515 B13632.280;36587 B13632.308;36724 B13632.282;42953 B13632.309;43193 B13632.284;43269 B13632.310;43436 B13632.286;36033 B13632.311;36515 B13632.288;36587 B13632.312;36724 B13632.290;42953 B13632.313;43193 B13632.292;43269 B13632.314;43436 B13632.294;42953 B13632.315;43193 B13632.296;43269 B13632.316;43436 B13632.298;43549 B13632.317;43571 B13632.300;43602 B13632.318;43617 B13632.302"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11832 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (85431) 16777216, degreeTerms% "11832 1;11834 -1;21059 -1;21450 -1;21477 -1;21537 -1;36070 -3;36526 -3;36587 -3;36724 -3;42991 -3;43204 -3;43269 -3;43436 -3;43553 -1;43579 -1;43602 -1;43617 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11834 B13632.270;21059 B13632.319;21450 B13632.273;21477 B13632.304;21537 B13632.274;36070 B13632.320;36526 B13632.277;36587 B13632.306;36724 B13632.278;36070 B13632.321;36526 B13632.281;36587 B13632.308;36724 B13632.282;42991 B13632.322;43204 B13632.285;43269 B13632.310;43436 B13632.286;36070 B13632.323;36526 B13632.289;36587 B13632.312;36724 B13632.290;42991 B13632.324;43204 B13632.293;43269 B13632.314;43436 B13632.294;42991 B13632.325;43204 B13632.297;43269 B13632.316;43436 B13632.298;43553 B13632.326;43579 B13632.301;43602 B13632.318;43617 B13632.302"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11832 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-812995) 67108864, degreeTerms% "11832 1;11833 -1;35640 -1;35825 -1;36033 -1;36515 -1;36070 -1;36526 -1;36587 -1;36724 -1;40578 -2;42872 -2;42953 -2;43193 -2;42991 -2;43204 -2;43269 -2;43436 -2;43385 -1;43518 -1;43549 -1;43571 -1;43553 -1;43579 -1;43602 -1;43617 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11833 B13632.327;35640 B13632.328;35825 B13632.275;36033 B13632.305;36515 B13632.276;36070 B13632.320;36526 B13632.277;36587 B13632.306;36724 B13632.278;40578 B13632.329;42872 B13632.283;42953 B13632.309;43193 B13632.284;42991 B13632.322;43204 B13632.285;43269 B13632.310;43436 B13632.286;40578 B13632.330;42872 B13632.291;42953 B13632.313;43193 B13632.292;42991 B13632.324;43204 B13632.293;43269 B13632.314;43436 B13632.294;43385 B13632.331;43518 B13632.299;43549 B13632.317;43571 B13632.300;43553 B13632.326;43579 B13632.301;43602 B13632.318;43617 B13632.302"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-812995) 67108864, degreeTerms% "11832 1;11833 -1;35640 -1;35825 -1;36033 -1;36515 -1;36070 -1;36526 -1;36587 -1;36724 -1;40578 -2;42872 -2;42953 -2;43193 -2;42991 -2;43204 -2;43269 -2;43436 -2;43385 -1;43518 -1;43549 -1;43571 -1;43553 -1;43579 -1;43602 -1;43617 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def row14 : WeightedRow := ⟨mkRat (-812995) 67108864, degreeTerms% "11832 1;11833 -1;35640 -1;35825 -1;36033 -1;36515 -1;36070 -1;36526 -1;36587 -1;36724 -1;40578 -2;42872 -2;42953 -2;43193 -2;42991 -2;43204 -2;43269 -2;43436 -2;43385 -1;43518 -1;43549 -1;43571 -1;43553 -1;43579 -1;43602 -1;43617 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11837 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-16735) 67108864, degreeTerms% "11837 1;11840 -1;20915 -1;21444 -2;21538 -1;35826 -3;36516 -6;36725 -3;42873 -3;43194 -6;43437 -3;43519 -1;43573 -2;43618 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11840 B13632.270;20915 B13632.271;21444 B13632.272;21444 B13632.273;21538 B13632.274;35826 B13632.275;36516 B13632.276;36516 B13632.277;36725 B13632.278;35826 B13632.279;36516 B13632.280;36516 B13632.281;36725 B13632.282;42873 B13632.283;43194 B13632.284;43194 B13632.285;43437 B13632.286;35826 B13632.287;36516 B13632.288;36516 B13632.289;36725 B13632.290;42873 B13632.291;43194 B13632.292;43194 B13632.293;43437 B13632.294;42873 B13632.295;43194 B13632.296;43194 B13632.297;43437 B13632.298;43519 B13632.299;43573 B13632.300;43573 B13632.301;43618 B13632.302"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows13808
end
