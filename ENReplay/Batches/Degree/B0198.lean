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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayDegreeMaskMoves.Rows12672
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791
public import ENReplay.Keys.P020
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037
public import ENReplay.Keys.P043
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import ENReplay.Keys.P069
public import ENReplay.Keys.P044
public import ENReplay.Keys.P062
public import ENReplay.Keys.P066

@[expose] public section

/- ENReplay.Batches.Degree.B0198 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows12672

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10621 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-184653) 8388608, degreeTerms% "10621 1;10626 -1;19153 -1;20534 -1;21131 -1;21333 -1;27889 -1;29463 -1;31811 -1;31966 -1;27976 -1;30031 -1;33452 -1;34159 -1;35798 -1;37675 -1;39977 -1;40164 -1;32746 -1;32994 -1;33932 -1;34250 -1;39309 -1;39660 -1;40050 -1;40238 -1;41166 -1;41327 -1;41950 -1;42012 -1;42374 -1;42439 -1;42650 -1;42770 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10626 B12672.0;19153 B12672.1;20534 B12672.2;21131 B12672.3;21333 B12672.4;27889 B12672.5;29463 B12672.6;31811 B12672.7;31966 B12672.8;27976 B12672.9;30031 B12672.10;33452 B12672.11;34159 B12672.12;35798 B12672.13;37675 B12672.14;39977 B12672.15;40164 B12672.16;32746 B12672.17;32994 B12672.18;33932 B12672.19;34250 B12672.20;39309 B12672.21;39660 B12672.22;40050 B12672.23;40238 B12672.24;41166 B12672.25;41327 B12672.26;41950 B12672.27;42012 B12672.28;42374 B12672.29;42439 B12672.30;42650 B12672.31;42770 B12672.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10621 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-612255) 33554432, degreeTerms% "10621 1;10625 -1;19605 -1;20582 -1;21131 -1;21333 -1;29014 -1;29541 -1;31811 -1;31966 -1;32680 -1;32936 -1;33452 -1;34159 -1;39231 -1;39569 -1;39977 -1;40164 -1;29347 -1;30117 -1;33932 -1;34250 -1;37614 -1;37730 -1;40050 -1;40238 -1;41228 -1;41384 -1;41950 -1;42012 -1;42494 -1;42551 -1;42650 -1;42770 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10625 B12672.0;19605 B12672.33;20582 B12672.34;21131 B12672.3;21333 B12672.4;29014 B12672.35;29541 B12672.36;31811 B12672.7;31966 B12672.8;32680 B12672.37;32936 B12672.38;33452 B12672.11;34159 B12672.12;39231 B12672.39;39569 B12672.40;39977 B12672.15;40164 B12672.16;29347 B12672.41;30117 B12672.42;33932 B12672.19;34250 B12672.20;37614 B12672.43;37730 B12672.44;40050 B12672.23;40238 B12672.24;41228 B12672.45;41384 B12672.46;41950 B12672.27;42012 B12672.28;42494 B12672.47;42551 B12672.48;42650 B12672.31;42770 B12672.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10621 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-641963) 67108864, degreeTerms% "10621 1;10624 -1;25832 -1;27365 -1;27889 -1;29463 -1;29014 -1;29541 -1;31811 -1;31966 -1;33224 -1;37373 -1;35798 -1;37675 -1;39231 -1;39569 -1;39977 -1;40164 -1;37121 -1;37422 -1;39309 -1;39660 -1;37614 -1;37730 -1;40050 -1;40238 -1;42130 -1;42208 -1;42374 -1;42439 -1;42494 -1;42551 -1;42650 -1;42770 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10624 B12672.0;25832 B12672.49;27365 B12672.50;27889 B12672.5;29463 B12672.6;29014 B12672.35;29541 B12672.36;31811 B12672.7;31966 B12672.8;33224 B12672.51;37373 B12672.52;35798 B12672.13;37675 B12672.14;39231 B12672.39;39569 B12672.40;39977 B12672.15;40164 B12672.16;37121 B12672.53;37422 B12672.54;39309 B12672.21;39660 B12672.22;37614 B12672.43;37730 B12672.44;40050 B12672.23;40238 B12672.24;42130 B12672.55;42208 B12672.56;42374 B12672.29;42439 B12672.30;42494 B12672.47;42551 B12672.48;42650 B12672.31;42770 B12672.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10621 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-572443) 16777216, degreeTerms% "10621 1;10623 -1;26637 -1;28633 -1;27976 -1;30031 -1;32680 -1;32936 -1;33452 -1;34159 -1;33224 -1;37373 -1;35798 -1;37675 -1;39231 -1;39569 -1;39977 -1;40164 -1;39183 -1;41042 -1;41166 -1;41327 -1;41228 -1;41384 -1;41950 -1;42012 -1;42130 -1;42208 -1;42374 -1;42439 -1;42494 -1;42551 -1;42650 -1;42770 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10623 B12672.0;26637 B12672.57;28633 B12672.58;27976 B12672.9;30031 B12672.10;32680 B12672.37;32936 B12672.38;33452 B12672.11;34159 B12672.12;33224 B12672.51;37373 B12672.52;35798 B12672.13;37675 B12672.14;39231 B12672.39;39569 B12672.40;39977 B12672.15;40164 B12672.16;39183 B12672.59;41042 B12672.60;41166 B12672.25;41327 B12672.26;41228 B12672.45;41384 B12672.46;41950 B12672.27;42012 B12672.28;42130 B12672.55;42208 B12672.56;42374 B12672.29;42439 B12672.30;42494 B12672.47;42551 B12672.48;42650 B12672.31;42770 B12672.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10621 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-371283) 67108864, degreeTerms% "10621 1;10622 -1;28169 -1;28820 -1;32746 -1;32994 -1;29347 -1;30117 -1;33932 -1;34250 -1;37121 -1;37422 -1;39309 -1;39660 -1;37614 -1;37730 -1;40050 -1;40238 -1;39183 -1;41042 -1;41166 -1;41327 -1;41228 -1;41384 -1;41950 -1;42012 -1;42130 -1;42208 -1;42374 -1;42439 -1;42494 -1;42551 -1;42650 -1;42770 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10622 B12672.0;28169 B12672.61;28820 B12672.62;32746 B12672.17;32994 B12672.18;29347 B12672.41;30117 B12672.42;33932 B12672.19;34250 B12672.20;37121 B12672.53;37422 B12672.54;39309 B12672.21;39660 B12672.22;37614 B12672.43;37730 B12672.44;40050 B12672.23;40238 B12672.24;39183 B12672.59;41042 B12672.60;41166 B12672.25;41327 B12672.26;41228 B12672.45;41384 B12672.46;41950 B12672.27;42012 B12672.28;42130 B12672.55;42208 B12672.56;42374 B12672.29;42439 B12672.30;42494 B12672.47;42551 B12672.48;42650 B12672.31;42770 B12672.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10628 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (53707) 33554432, degreeTerms% "10628 1;10634 -1;18777 -1;20535 -1;20585 -1;21334 -1;27362 -1;29464 -1;29545 -1;31967 -1;28634 -1;30032 -1;32937 -1;34161 -1;37367 -1;37655 -1;39570 -1;40165 -1;28825 -1;32998 -1;30122 -1;34256 -1;37425 -1;39664 -1;37734 -1;40243 -1;41044 -1;41328 -1;41389 -1;42013 -1;42209 -1;42440 -1;42552 -1;42771 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10634 B12672.0;18777 B12672.63;20535 B12672.2;20585 B12672.34;21334 B12672.4;27362 B12672.50;29464 B12672.6;29545 B12672.36;31967 B12672.8;28634 B12672.58;30032 B12672.10;32937 B12672.38;34161 B12672.12;37367 B12672.52;37655 B12672.14;39570 B12672.40;40165 B12672.16;28825 B12672.62;32998 B12672.18;30122 B12672.42;34256 B12672.20;37425 B12672.54;39664 B12672.22;37734 B12672.44;40243 B12672.24;41044 B12672.60;41328 B12672.26;41389 B12672.46;42013 B12672.28;42209 B12672.56;42440 B12672.30;42552 B12672.64;42771 B12672.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10628 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-717751) 33554432, degreeTerms% "10628 1;10633 -1;19154 -1;20535 -1;21133 -1;21334 -1;27880 -1;29464 -1;31812 -1;31967 -1;27977 -1;30032 -1;33454 -1;34161 -1;35777 -1;37655 -1;39979 -1;40165 -1;32751 -1;32998 -1;33942 -1;34256 -1;39313 -1;39664 -1;40055 -1;40243 -1;41169 -1;41328 -1;41953 -1;42013 -1;42375 -1;42440 -1;42651 -1;42771 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10633 B12672.0;19154 B12672.1;20535 B12672.2;21133 B12672.3;21334 B12672.4;27880 B12672.5;29464 B12672.6;31812 B12672.7;31967 B12672.8;27977 B12672.9;30032 B12672.10;33454 B12672.11;34161 B12672.12;35777 B12672.13;37655 B12672.14;39979 B12672.15;40165 B12672.16;32751 B12672.17;32998 B12672.18;33942 B12672.19;34256 B12672.20;39313 B12672.21;39664 B12672.22;40055 B12672.23;40243 B12672.24;41169 B12672.25;41328 B12672.26;41953 B12672.27;42013 B12672.28;42375 B12672.29;42440 B12672.30;42651 B12672.31;42771 B12672.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10628 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-489425) 67108864, degreeTerms% "10628 1;10632 -1;19613 -1;20585 -1;21133 -1;21334 -1;29020 -1;29545 -1;31812 -1;31967 -1;32681 -1;32937 -1;33454 -1;34161 -1;39232 -1;39570 -1;39979 -1;40165 -1;29357 -1;30122 -1;33942 -1;34256 -1;37620 -1;37734 -1;40055 -1;40243 -1;41233 -1;41389 -1;41953 -1;42013 -1;42495 -1;42552 -1;42651 -1;42771 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10632 B12672.0;19613 B12672.33;20585 B12672.34;21133 B12672.3;21334 B12672.4;29020 B12672.35;29545 B12672.36;31812 B12672.7;31967 B12672.8;32681 B12672.37;32937 B12672.38;33454 B12672.11;34161 B12672.12;39232 B12672.39;39570 B12672.40;39979 B12672.15;40165 B12672.16;29357 B12672.41;30122 B12672.42;33942 B12672.19;34256 B12672.20;37620 B12672.43;37734 B12672.44;40055 B12672.23;40243 B12672.24;41233 B12672.45;41389 B12672.46;41953 B12672.27;42013 B12672.28;42495 B12672.65;42552 B12672.64;42651 B12672.31;42771 B12672.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10628 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-201703) 67108864, degreeTerms% "10628 1;10631 -1;25799 -1;27362 -1;27880 -1;29464 -1;29020 -1;29545 -1;31812 -1;31967 -1;33170 -1;37367 -1;35777 -1;37655 -1;39232 -1;39570 -1;39979 -1;40165 -1;37113 -1;37425 -1;39313 -1;39664 -1;37620 -1;37734 -1;40055 -1;40243 -1;42098 -1;42209 -1;42375 -1;42440 -1;42495 -1;42552 -1;42651 -1;42771 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10631 B12672.0;25799 B12672.49;27362 B12672.50;27880 B12672.5;29464 B12672.6;29020 B12672.35;29545 B12672.36;31812 B12672.7;31967 B12672.8;33170 B12672.51;37367 B12672.52;35777 B12672.13;37655 B12672.14;39232 B12672.39;39570 B12672.40;39979 B12672.15;40165 B12672.16;37113 B12672.66;37425 B12672.54;39313 B12672.21;39664 B12672.22;37620 B12672.43;37734 B12672.44;40055 B12672.23;40243 B12672.24;42098 B12672.67;42209 B12672.56;42375 B12672.29;42440 B12672.30;42495 B12672.65;42552 B12672.64;42651 B12672.31;42771 B12672.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10628 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-498805) 67108864, degreeTerms% "10628 1;10630 -1;26632 -1;28634 -1;27977 -1;30032 -1;32681 -1;32937 -1;33454 -1;34161 -1;33170 -1;37367 -1;35777 -1;37655 -1;39232 -1;39570 -1;39979 -1;40165 -1;39176 -1;41044 -1;41169 -1;41328 -1;41233 -1;41389 -1;41953 -1;42013 -1;42098 -1;42209 -1;42375 -1;42440 -1;42495 -1;42552 -1;42651 -1;42771 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10630 B12672.0;26632 B12672.57;28634 B12672.58;27977 B12672.9;30032 B12672.10;32681 B12672.37;32937 B12672.38;33454 B12672.11;34161 B12672.12;33170 B12672.51;37367 B12672.52;35777 B12672.13;37655 B12672.14;39232 B12672.39;39570 B12672.40;39979 B12672.15;40165 B12672.16;39176 B12672.59;41044 B12672.60;41169 B12672.25;41328 B12672.26;41233 B12672.45;41389 B12672.46;41953 B12672.27;42013 B12672.28;42098 B12672.67;42209 B12672.56;42375 B12672.29;42440 B12672.30;42495 B12672.65;42552 B12672.64;42651 B12672.31;42771 B12672.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10628 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-163539) 16777216, degreeTerms% "10628 1;10629 -1;28174 -1;28825 -1;32751 -1;32998 -1;29357 -1;30122 -1;33942 -1;34256 -1;37113 -1;37425 -1;39313 -1;39664 -1;37620 -1;37734 -1;40055 -1;40243 -1;39176 -1;41044 -1;41169 -1;41328 -1;41233 -1;41389 -1;41953 -1;42013 -1;42098 -1;42209 -1;42375 -1;42440 -1;42495 -1;42552 -1;42651 -1;42771 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10629 B12672.0;28174 B12672.61;28825 B12672.62;32751 B12672.17;32998 B12672.18;29357 B12672.41;30122 B12672.42;33942 B12672.19;34256 B12672.20;37113 B12672.66;37425 B12672.54;39313 B12672.21;39664 B12672.22;37620 B12672.43;37734 B12672.44;40055 B12672.23;40243 B12672.24;39176 B12672.59;41044 B12672.60;41169 B12672.25;41328 B12672.26;41233 B12672.45;41389 B12672.46;41953 B12672.27;42013 B12672.28;42098 B12672.67;42209 B12672.56;42375 B12672.29;42440 B12672.30;42495 B12672.65;42552 B12672.64;42651 B12672.31;42771 B12672.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10635 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-844161) 67108864, degreeTerms% "10635 1;10641 -1;18778 -1;20536 -1;20586 -1;21335 -1;27366 -1;29466 -1;29546 -1;31968 -1;28635 -1;30034 -1;32938 -1;34162 -1;37374 -1;37676 -1;39571 -1;40166 -1;28823 -1;32997 -1;30121 -1;34255 -1;37426 -1;39665 -1;37735 -1;40244 -1;41043 -1;41329 -1;41388 -1;42014 -1;42210 -1;42441 -1;42553 -1;42772 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10641 B12672.0;18778 B12672.63;20536 B12672.2;20586 B12672.34;21335 B12672.4;27366 B12672.50;29466 B12672.6;29546 B12672.36;31968 B12672.8;28635 B12672.58;30034 B12672.10;32938 B12672.38;34162 B12672.12;37374 B12672.52;37676 B12672.14;39571 B12672.40;40166 B12672.16;28823 B12672.62;32997 B12672.18;30121 B12672.42;34255 B12672.20;37426 B12672.54;39665 B12672.22;37735 B12672.44;40244 B12672.24;41043 B12672.60;41329 B12672.26;41388 B12672.46;42014 B12672.28;42210 B12672.56;42441 B12672.30;42553 B12672.64;42772 B12672.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10635 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-79665) 33554432, degreeTerms% "10635 1;10640 -1;19155 -1;20536 -1;21134 -1;21335 -1;27891 -1;29466 -1;31814 -1;31968 -1;27979 -1;30034 -1;33455 -1;34162 -1;35792 -1;37676 -1;39980 -1;40166 -1;32749 -1;32997 -1;33940 -1;34255 -1;39314 -1;39665 -1;40056 -1;40244 -1;41168 -1;41329 -1;41952 -1;42014 -1;42376 -1;42441 -1;42652 -1;42772 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10640 B12672.0;19155 B12672.1;20536 B12672.2;21134 B12672.3;21335 B12672.4;27891 B12672.5;29466 B12672.6;31814 B12672.7;31968 B12672.8;27979 B12672.9;30034 B12672.10;33455 B12672.11;34162 B12672.12;35792 B12672.13;37676 B12672.14;39980 B12672.15;40166 B12672.16;32749 B12672.17;32997 B12672.18;33940 B12672.19;34255 B12672.20;39314 B12672.21;39665 B12672.22;40056 B12672.23;40244 B12672.24;41168 B12672.25;41329 B12672.26;41952 B12672.27;42014 B12672.28;42376 B12672.29;42441 B12672.30;42652 B12672.31;42772 B12672.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10635 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-116769) 16777216, degreeTerms% "10635 1;10639 -1;19614 -1;20586 -1;21134 -1;21335 -1;29022 -1;29546 -1;31814 -1;31968 -1;32682 -1;32938 -1;33455 -1;34162 -1;39233 -1;39571 -1;39980 -1;40166 -1;29355 -1;30121 -1;33940 -1;34255 -1;37622 -1;37735 -1;40056 -1;40244 -1;41232 -1;41388 -1;41952 -1;42014 -1;42496 -1;42553 -1;42652 -1;42772 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10639 B12672.0;19614 B12672.33;20586 B12672.34;21134 B12672.3;21335 B12672.4;29022 B12672.35;29546 B12672.36;31814 B12672.7;31968 B12672.8;32682 B12672.37;32938 B12672.38;33455 B12672.11;34162 B12672.12;39233 B12672.39;39571 B12672.40;39980 B12672.15;40166 B12672.16;29355 B12672.41;30121 B12672.42;33940 B12672.19;34255 B12672.20;37622 B12672.43;37735 B12672.44;40056 B12672.23;40244 B12672.24;41232 B12672.45;41388 B12672.46;41952 B12672.27;42014 B12672.28;42496 B12672.65;42553 B12672.64;42652 B12672.31;42772 B12672.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10635 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-532761) 67108864, degreeTerms% "10635 1;10638 -1;25833 -1;27366 -1;27891 -1;29466 -1;29022 -1;29546 -1;31814 -1;31968 -1;33222 -1;37374 -1;35792 -1;37676 -1;39233 -1;39571 -1;39980 -1;40166 -1;37123 -1;37426 -1;39314 -1;39665 -1;37622 -1;37735 -1;40056 -1;40244 -1;42131 -1;42210 -1;42376 -1;42441 -1;42496 -1;42553 -1;42652 -1;42772 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10638 B12672.0;25833 B12672.49;27366 B12672.50;27891 B12672.5;29466 B12672.6;29022 B12672.35;29546 B12672.36;31814 B12672.7;31968 B12672.8;33222 B12672.51;37374 B12672.52;35792 B12672.13;37676 B12672.14;39233 B12672.39;39571 B12672.40;39980 B12672.15;40166 B12672.16;37123 B12672.53;37426 B12672.54;39314 B12672.21;39665 B12672.22;37622 B12672.43;37735 B12672.44;40056 B12672.23;40244 B12672.24;42131 B12672.67;42210 B12672.56;42376 B12672.29;42441 B12672.30;42496 B12672.65;42553 B12672.64;42652 B12672.31;42772 B12672.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10635 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-749863) 67108864, degreeTerms% "10635 1;10637 -1;26638 -1;28635 -1;27979 -1;30034 -1;32682 -1;32938 -1;33455 -1;34162 -1;33222 -1;37374 -1;35792 -1;37676 -1;39233 -1;39571 -1;39980 -1;40166 -1;39158 -1;41043 -1;41168 -1;41329 -1;41232 -1;41388 -1;41952 -1;42014 -1;42131 -1;42210 -1;42376 -1;42441 -1;42496 -1;42553 -1;42652 -1;42772 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10637 B12672.0;26638 B12672.57;28635 B12672.58;27979 B12672.9;30034 B12672.10;32682 B12672.37;32938 B12672.38;33455 B12672.11;34162 B12672.12;33222 B12672.51;37374 B12672.52;35792 B12672.13;37676 B12672.14;39233 B12672.39;39571 B12672.40;39980 B12672.15;40166 B12672.16;39158 B12672.59;41043 B12672.60;41168 B12672.25;41329 B12672.26;41232 B12672.45;41388 B12672.46;41952 B12672.27;42014 B12672.28;42131 B12672.67;42210 B12672.56;42376 B12672.29;42441 B12672.30;42496 B12672.65;42553 B12672.64;42652 B12672.31;42772 B12672.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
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

end EN.Certificate.ReplayDegreeRows.Rows12672
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12688

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10635 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-714385) 33554432, degreeTerms% "10635 1;10636 -1;28172 -1;28823 -1;32749 -1;32997 -1;29355 -1;30121 -1;33940 -1;34255 -1;37123 -1;37426 -1;39314 -1;39665 -1;37622 -1;37735 -1;40056 -1;40244 -1;39158 -1;41043 -1;41168 -1;41329 -1;41232 -1;41388 -1;41952 -1;42014 -1;42131 -1;42210 -1;42376 -1;42441 -1;42496 -1;42553 -1;42652 -1;42772 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10636 B12672.0;28172 B12672.61;28823 B12672.62;32749 B12672.17;32997 B12672.18;29355 B12672.41;30121 B12672.42;33940 B12672.19;34255 B12672.20;37123 B12672.53;37426 B12672.54;39314 B12672.21;39665 B12672.22;37622 B12672.43;37735 B12672.44;40056 B12672.23;40244 B12672.24;39158 B12672.59;41043 B12672.60;41168 B12672.25;41329 B12672.26;41232 B12672.45;41388 B12672.46;41952 B12672.27;42014 B12672.28;42131 B12672.67;42210 B12672.56;42376 B12672.29;42441 B12672.30;42496 B12672.65;42553 B12672.64;42652 B12672.31;42772 B12672.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10642 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1393953) 67108864, degreeTerms% "10642 1;10648 -1;18779 -1;20537 -1;20583 -1;21336 -1;27367 -1;29467 -1;29542 -1;31969 -1;28638 -1;30041 -1;32940 -1;34165 -1;37375 -1;37680 -1;39573 -1;40170 -1;28821 -1;32995 -1;30119 -1;34252 -1;37423 -1;39661 -1;37732 -1;40240 -1;41046 -1;41333 -1;41387 -1;42019 -1;42211 -1;42442 -1;42552 -1;42773 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10648 B12672.0;18779 B12672.63;20537 B12672.2;20583 B12672.34;21336 B12672.4;27367 B12672.50;29467 B12672.6;29542 B12672.36;31969 B12672.8;28638 B12672.58;30041 B12672.10;32940 B12672.38;34165 B12672.12;37375 B12672.52;37680 B12672.14;39573 B12672.40;40170 B12672.16;28821 B12672.62;32995 B12672.18;30119 B12672.42;34252 B12672.20;37423 B12672.54;39661 B12672.22;37732 B12672.44;40240 B12672.24;41046 B12672.60;41333 B12672.26;41387 B12672.46;42019 B12672.28;42211 B12672.56;42442 B12672.30;42552 B12672.48;42773 B12672.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10642 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1848073) 67108864, degreeTerms% "10642 1;10647 -1;19160 -1;20537 -1;21136 -1;21336 -1;27895 -1;29467 -1;31815 -1;31969 -1;27985 -1;30041 -1;33461 -1;34165 -1;35801 -1;37680 -1;39982 -1;40170 -1;32747 -1;32995 -1;33934 -1;34252 -1;39310 -1;39661 -1;40052 -1;40240 -1;41171 -1;41333 -1;41956 -1;42019 -1;42377 -1;42442 -1;42653 -1;42773 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10647 B12672.0;19160 B12672.1;20537 B12672.2;21136 B12672.3;21336 B12672.4;27895 B12672.5;29467 B12672.6;31815 B12672.7;31969 B12672.8;27985 B12672.9;30041 B12672.10;33461 B12672.11;34165 B12672.12;35801 B12672.13;37680 B12672.14;39982 B12672.15;40170 B12672.16;32747 B12672.17;32995 B12672.18;33934 B12672.19;34252 B12672.20;39310 B12672.21;39661 B12672.22;40052 B12672.23;40240 B12672.24;41171 B12672.25;41333 B12672.26;41956 B12672.27;42019 B12672.28;42377 B12672.29;42442 B12672.30;42653 B12672.31;42773 B12672.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10642 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-771453) 33554432, degreeTerms% "10642 1;10646 -1;19606 -1;20583 -1;21136 -1;21336 -1;29004 -1;29542 -1;31815 -1;31969 -1;32685 -1;32940 -1;33461 -1;34165 -1;39235 -1;39573 -1;39982 -1;40170 -1;29348 -1;30119 -1;33934 -1;34252 -1;37603 -1;37732 -1;40052 -1;40240 -1;41231 -1;41387 -1;41956 -1;42019 -1;42495 -1;42552 -1;42653 -1;42773 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10646 B12672.0;19606 B12672.33;20583 B12672.34;21136 B12672.3;21336 B12672.4;29004 B12672.35;29542 B12672.36;31815 B12672.7;31969 B12672.8;32685 B12672.37;32940 B12672.38;33461 B12672.11;34165 B12672.12;39235 B12672.39;39573 B12672.40;39982 B12672.15;40170 B12672.16;29348 B12672.41;30119 B12672.42;33934 B12672.19;34252 B12672.20;37603 B12672.43;37732 B12672.44;40052 B12672.23;40240 B12672.24;41231 B12672.45;41387 B12672.46;41956 B12672.27;42019 B12672.28;42495 B12672.47;42552 B12672.48;42653 B12672.31;42773 B12672.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10642 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2080183) 67108864, degreeTerms% "10642 1;10645 -1;25807 -1;27367 -1;27895 -1;29467 -1;29004 -1;29542 -1;31815 -1;31969 -1;33189 -1;37375 -1;35801 -1;37680 -1;39235 -1;39573 -1;39982 -1;40170 -1;37105 -1;37423 -1;39310 -1;39661 -1;37603 -1;37732 -1;40052 -1;40240 -1;42120 -1;42211 -1;42377 -1;42442 -1;42495 -1;42552 -1;42653 -1;42773 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10645 B12672.0;25807 B12672.49;27367 B12672.50;27895 B12672.5;29467 B12672.6;29004 B12672.35;29542 B12672.36;31815 B12672.7;31969 B12672.8;33189 B12672.51;37375 B12672.52;35801 B12672.13;37680 B12672.14;39235 B12672.39;39573 B12672.40;39982 B12672.15;40170 B12672.16;37105 B12672.66;37423 B12672.54;39310 B12672.21;39661 B12672.22;37603 B12672.43;37732 B12672.44;40052 B12672.23;40240 B12672.24;42120 B12672.67;42211 B12672.56;42377 B12672.29;42442 B12672.30;42495 B12672.47;42552 B12672.48;42653 B12672.31;42773 B12672.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10642 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1549103) 33554432, degreeTerms% "10642 1;10644 -1;26641 -1;28638 -1;27985 -1;30041 -1;32685 -1;32940 -1;33461 -1;34165 -1;33189 -1;37375 -1;35801 -1;37680 -1;39235 -1;39573 -1;39982 -1;40170 -1;39185 -1;41046 -1;41171 -1;41333 -1;41231 -1;41387 -1;41956 -1;42019 -1;42120 -1;42211 -1;42377 -1;42442 -1;42495 -1;42552 -1;42653 -1;42773 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10644 B12672.0;26641 B12672.57;28638 B12672.58;27985 B12672.9;30041 B12672.10;32685 B12672.37;32940 B12672.38;33461 B12672.11;34165 B12672.12;33189 B12672.51;37375 B12672.52;35801 B12672.13;37680 B12672.14;39235 B12672.39;39573 B12672.40;39982 B12672.15;40170 B12672.16;39185 B12672.59;41046 B12672.60;41171 B12672.25;41333 B12672.26;41231 B12672.45;41387 B12672.46;41956 B12672.27;42019 B12672.28;42120 B12672.67;42211 B12672.56;42377 B12672.29;42442 B12672.30;42495 B12672.47;42552 B12672.48;42653 B12672.31;42773 B12672.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10642 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-828967) 33554432, degreeTerms% "10642 1;10643 -1;28170 -1;28821 -1;32747 -1;32995 -1;29348 -1;30119 -1;33934 -1;34252 -1;37105 -1;37423 -1;39310 -1;39661 -1;37603 -1;37732 -1;40052 -1;40240 -1;39185 -1;41046 -1;41171 -1;41333 -1;41231 -1;41387 -1;41956 -1;42019 -1;42120 -1;42211 -1;42377 -1;42442 -1;42495 -1;42552 -1;42653 -1;42773 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10643 B12672.0;28170 B12672.61;28821 B12672.62;32747 B12672.17;32995 B12672.18;29348 B12672.41;30119 B12672.42;33934 B12672.19;34252 B12672.20;37105 B12672.66;37423 B12672.54;39310 B12672.21;39661 B12672.22;37603 B12672.43;37732 B12672.44;40052 B12672.23;40240 B12672.24;39185 B12672.59;41046 B12672.60;41171 B12672.25;41333 B12672.26;41231 B12672.45;41387 B12672.46;41956 B12672.27;42019 B12672.28;42120 B12672.67;42211 B12672.56;42377 B12672.29;42442 B12672.30;42495 B12672.47;42552 B12672.48;42653 B12672.31;42773 B12672.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10649 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (702347) 33554432, degreeTerms% "10649 1;10655 -1;18780 -1;20538 -1;20584 -1;21337 -1;27369 -1;29468 -1;29544 -1;31970 -1;28636 -1;30039 -1;32939 -1;34164 -1;37377 -1;37682 -1;39574 -1;40171 -1;28822 -1;32996 -1;30120 -1;34253 -1;37424 -1;39662 -1;37733 -1;40241 -1;41045 -1;41332 -1;41386 -1;42018 -1;42212 -1;42443 -1;42553 -1;42774 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10655 B12672.0;18780 B12672.63;20538 B12672.2;20584 B12672.34;21337 B12672.4;27369 B12672.50;29468 B12672.6;29544 B12672.36;31970 B12672.8;28636 B12672.58;30039 B12672.10;32939 B12672.38;34164 B12672.12;37377 B12672.52;37682 B12672.14;39574 B12672.40;40171 B12672.16;28822 B12672.62;32996 B12672.18;30120 B12672.42;34253 B12672.20;37424 B12672.54;39662 B12672.22;37733 B12672.44;40241 B12672.24;41045 B12672.60;41332 B12672.26;41386 B12672.46;42018 B12672.28;42212 B12672.56;42443 B12672.30;42553 B12672.48;42774 B12672.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10649 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1425505) 67108864, degreeTerms% "10649 1;10654 -1;19161 -1;20538 -1;21137 -1;21337 -1;27897 -1;29468 -1;31817 -1;31970 -1;27983 -1;30039 -1;33459 -1;34164 -1;35804 -1;37682 -1;39983 -1;40171 -1;32748 -1;32996 -1;33935 -1;34253 -1;39311 -1;39662 -1;40053 -1;40241 -1;41170 -1;41332 -1;41955 -1;42018 -1;42378 -1;42443 -1;42654 -1;42774 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10654 B12672.0;19161 B12672.1;20538 B12672.2;21137 B12672.3;21337 B12672.4;27897 B12672.5;29468 B12672.6;31817 B12672.7;31970 B12672.8;27983 B12672.9;30039 B12672.10;33459 B12672.11;34164 B12672.12;35804 B12672.13;37682 B12672.14;39983 B12672.15;40171 B12672.16;32748 B12672.17;32996 B12672.18;33935 B12672.19;34253 B12672.20;39311 B12672.21;39662 B12672.22;40053 B12672.23;40241 B12672.24;41170 B12672.25;41332 B12672.26;41955 B12672.27;42018 B12672.28;42378 B12672.29;42443 B12672.30;42654 B12672.31;42774 B12672.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10649 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1289105) 67108864, degreeTerms% "10649 1;10653 -1;19607 -1;20584 -1;21137 -1;21337 -1;29016 -1;29544 -1;31817 -1;31970 -1;32683 -1;32939 -1;33459 -1;34164 -1;39236 -1;39574 -1;39983 -1;40171 -1;29350 -1;30120 -1;33935 -1;34253 -1;37616 -1;37733 -1;40053 -1;40241 -1;41230 -1;41386 -1;41955 -1;42018 -1;42496 -1;42553 -1;42654 -1;42774 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10653 B12672.0;19607 B12672.33;20584 B12672.34;21137 B12672.3;21337 B12672.4;29016 B12672.35;29544 B12672.36;31817 B12672.7;31970 B12672.8;32683 B12672.37;32939 B12672.38;33459 B12672.11;34164 B12672.12;39236 B12672.39;39574 B12672.40;39983 B12672.15;40171 B12672.16;29350 B12672.41;30120 B12672.42;33935 B12672.19;34253 B12672.20;37616 B12672.43;37733 B12672.44;40053 B12672.23;40241 B12672.24;41230 B12672.45;41386 B12672.46;41955 B12672.27;42018 B12672.28;42496 B12672.47;42553 B12672.48;42654 B12672.31;42774 B12672.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10649 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-236709) 33554432, degreeTerms% "10649 1;10652 -1;25834 -1;27369 -1;27897 -1;29468 -1;29016 -1;29544 -1;31817 -1;31970 -1;33210 -1;37377 -1;35804 -1;37682 -1;39236 -1;39574 -1;39983 -1;40171 -1;37122 -1;37424 -1;39311 -1;39662 -1;37616 -1;37733 -1;40053 -1;40241 -1;42128 -1;42212 -1;42378 -1;42443 -1;42496 -1;42553 -1;42654 -1;42774 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10652 B12672.0;25834 B12672.49;27369 B12672.50;27897 B12672.5;29468 B12672.6;29016 B12672.35;29544 B12672.36;31817 B12672.7;31970 B12672.8;33210 B12672.51;37377 B12672.52;35804 B12672.13;37682 B12672.14;39236 B12672.39;39574 B12672.40;39983 B12672.15;40171 B12672.16;37122 B12672.53;37424 B12672.54;39311 B12672.21;39662 B12672.22;37616 B12672.43;37733 B12672.44;40053 B12672.23;40241 B12672.24;42128 B12672.67;42212 B12672.56;42378 B12672.29;42443 B12672.30;42496 B12672.47;42553 B12672.48;42654 B12672.31;42774 B12672.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10649 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-713581) 33554432, degreeTerms% "10649 1;10651 -1;26611 -1;28636 -1;27983 -1;30039 -1;32683 -1;32939 -1;33459 -1;34164 -1;33210 -1;37377 -1;35804 -1;37682 -1;39236 -1;39574 -1;39983 -1;40171 -1;39141 -1;41045 -1;41170 -1;41332 -1;41230 -1;41386 -1;41955 -1;42018 -1;42128 -1;42212 -1;42378 -1;42443 -1;42496 -1;42553 -1;42654 -1;42774 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10651 B12672.0;26611 B12672.57;28636 B12672.58;27983 B12672.9;30039 B12672.10;32683 B12672.37;32939 B12672.38;33459 B12672.11;34164 B12672.12;33210 B12672.51;37377 B12672.52;35804 B12672.13;37682 B12672.14;39236 B12672.39;39574 B12672.40;39983 B12672.15;40171 B12672.16;39141 B12672.59;41045 B12672.60;41170 B12672.25;41332 B12672.26;41230 B12672.45;41386 B12672.46;41955 B12672.27;42018 B12672.28;42128 B12672.67;42212 B12672.56;42378 B12672.29;42443 B12672.30;42496 B12672.47;42553 B12672.48;42654 B12672.31;42774 B12672.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10649 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-485725) 33554432, degreeTerms% "10649 1;10650 -1;28171 -1;28822 -1;32748 -1;32996 -1;29350 -1;30120 -1;33935 -1;34253 -1;37122 -1;37424 -1;39311 -1;39662 -1;37616 -1;37733 -1;40053 -1;40241 -1;39141 -1;41045 -1;41170 -1;41332 -1;41230 -1;41386 -1;41955 -1;42018 -1;42128 -1;42212 -1;42378 -1;42443 -1;42496 -1;42553 -1;42654 -1;42774 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10650 B12672.0;28171 B12672.61;28822 B12672.62;32748 B12672.17;32996 B12672.18;29350 B12672.41;30120 B12672.42;33935 B12672.19;34253 B12672.20;37122 B12672.53;37424 B12672.54;39311 B12672.21;39662 B12672.22;37616 B12672.43;37733 B12672.44;40053 B12672.23;40241 B12672.24;39141 B12672.59;41045 B12672.60;41170 B12672.25;41332 B12672.26;41230 B12672.45;41386 B12672.46;41955 B12672.27;42018 B12672.28;42128 B12672.67;42212 B12672.56;42378 B12672.29;42443 B12672.30;42496 B12672.47;42553 B12672.48;42654 B12672.31;42774 B12672.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10656 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-165681) 16777216, degreeTerms% "10656 1;10662 -1;18781 -1;20539 -1;20595 -1;21338 -1;27361 -1;29470 -1;29563 -1;31972 -1;28639 -1;30042 -1;32942 -1;34174 -1;37366 -1;37653 -1;39577 -1;40172 -1;28840 -1;33013 -1;30142 -1;34283 -1;37433 -1;39686 -1;37745 -1;40259 -1;41055 -1;41334 -1;41402 -1;42020 -1;42213 -1;42444 -1;42554 -1;42775 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10662 B12672.0;18781 B12672.63;20539 B12672.2;20595 B12672.34;21338 B12672.4;27361 B12672.50;29470 B12672.6;29563 B12672.36;31972 B12672.8;28639 B12672.58;30042 B12672.10;32942 B12672.38;34174 B12672.12;37366 B12672.52;37653 B12672.14;39577 B12672.40;40172 B12672.16;28840 B12672.62;33013 B12672.18;30142 B12672.42;34283 B12672.20;37433 B12672.54;39686 B12672.22;37745 B12672.44;40259 B12672.24;41055 B12672.60;41334 B12672.26;41402 B12672.46;42020 B12672.28;42213 B12672.56;42444 B12672.30;42554 B12672.64;42775 B12672.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10656 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1498409) 67108864, degreeTerms% "10656 1;10661 -1;19162 -1;20539 -1;21142 -1;21338 -1;27879 -1;29470 -1;31819 -1;31972 -1;27986 -1;30042 -1;33473 -1;34174 -1;35774 -1;37653 -1;39986 -1;40172 -1;32771 -1;33013 -1;33972 -1;34283 -1;39335 -1;39686 -1;40085 -1;40259 -1;41174 -1;41334 -1;41959 -1;42020 -1;42379 -1;42444 -1;42655 -1;42775 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10661 B12672.0;19162 B12672.1;20539 B12672.2;21142 B12672.68;21338 B12672.4;27879 B12672.5;29470 B12672.6;31819 B12672.7;31972 B12672.8;27986 B12672.9;30042 B12672.10;33473 B12672.11;34174 B12672.12;35774 B12672.13;37653 B12672.14;39986 B12672.15;40172 B12672.16;32771 B12672.17;33013 B12672.18;33972 B12672.69;34283 B12672.20;39335 B12672.21;39686 B12672.22;40085 B12672.23;40259 B12672.24;41174 B12672.70;41334 B12672.26;41959 B12672.71;42020 B12672.28;42379 B12672.29;42444 B12672.30;42655 B12672.31;42775 B12672.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10656 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-357167) 16777216, degreeTerms% "10656 1;10660 -1;19657 -1;20595 -1;21142 -1;21338 -1;29035 -1;29563 -1;31819 -1;31972 -1;32687 -1;32942 -1;33473 -1;34174 -1;39239 -1;39577 -1;39986 -1;40172 -1;29412 -1;30142 -1;33972 -1;34283 -1;37638 -1;37745 -1;40085 -1;40259 -1;41258 -1;41402 -1;41959 -1;42020 -1;42497 -1;42554 -1;42655 -1;42775 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10660 B12672.0;19657 B12672.33;20595 B12672.34;21142 B12672.68;21338 B12672.4;29035 B12672.72;29563 B12672.36;31819 B12672.7;31972 B12672.8;32687 B12672.37;32942 B12672.38;33473 B12672.11;34174 B12672.12;39239 B12672.39;39577 B12672.40;39986 B12672.15;40172 B12672.16;29412 B12672.41;30142 B12672.42;33972 B12672.69;34283 B12672.20;37638 B12672.73;37745 B12672.44;40085 B12672.23;40259 B12672.24;41258 B12672.45;41402 B12672.46;41959 B12672.71;42020 B12672.28;42497 B12672.65;42554 B12672.64;42655 B12672.31;42775 B12672.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows12688
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12704

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10656 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3151) 131072, degreeTerms% "10656 1;10659 -1;25793 -1;27361 -1;27879 -1;29470 -1;29035 -1;29563 -1;31819 -1;31972 -1;33161 -1;37366 -1;35774 -1;37653 -1;39239 -1;39577 -1;39986 -1;40172 -1;37107 -1;37433 -1;39335 -1;39686 -1;37638 -1;37745 -1;40085 -1;40259 -1;42089 -1;42213 -1;42379 -1;42444 -1;42497 -1;42554 -1;42655 -1;42775 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10659 B12672.0;25793 B12672.49;27361 B12672.50;27879 B12672.5;29470 B12672.6;29035 B12672.72;29563 B12672.36;31819 B12672.7;31972 B12672.8;33161 B12672.51;37366 B12672.52;35774 B12672.13;37653 B12672.14;39239 B12672.39;39577 B12672.40;39986 B12672.15;40172 B12672.16;37107 B12672.66;37433 B12672.54;39335 B12672.21;39686 B12672.22;37638 B12672.73;37745 B12672.44;40085 B12672.23;40259 B12672.24;42089 B12672.67;42213 B12672.56;42379 B12672.29;42444 B12672.30;42497 B12672.65;42554 B12672.64;42655 B12672.31;42775 B12672.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10656 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-997109) 67108864, degreeTerms% "10656 1;10658 -1;26631 -1;28639 -1;27986 -1;30042 -1;32687 -1;32942 -1;33473 -1;34174 -1;33161 -1;37366 -1;35774 -1;37653 -1;39239 -1;39577 -1;39986 -1;40172 -1;39174 -1;41055 -1;41174 -1;41334 -1;41258 -1;41402 -1;41959 -1;42020 -1;42089 -1;42213 -1;42379 -1;42444 -1;42497 -1;42554 -1;42655 -1;42775 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10658 B12672.0;26631 B12672.57;28639 B12672.58;27986 B12672.9;30042 B12672.10;32687 B12672.37;32942 B12672.38;33473 B12672.11;34174 B12672.12;33161 B12672.51;37366 B12672.52;35774 B12672.13;37653 B12672.14;39239 B12672.39;39577 B12672.40;39986 B12672.15;40172 B12672.16;39174 B12672.59;41055 B12672.60;41174 B12672.70;41334 B12672.26;41258 B12672.45;41402 B12672.46;41959 B12672.71;42020 B12672.28;42089 B12672.67;42213 B12672.56;42379 B12672.29;42444 B12672.30;42497 B12672.65;42554 B12672.64;42655 B12672.31;42775 B12672.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10656 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-846269) 67108864, degreeTerms% "10656 1;10657 -1;28189 -1;28840 -1;32771 -1;33013 -1;29412 -1;30142 -1;33972 -1;34283 -1;37107 -1;37433 -1;39335 -1;39686 -1;37638 -1;37745 -1;40085 -1;40259 -1;39174 -1;41055 -1;41174 -1;41334 -1;41258 -1;41402 -1;41959 -1;42020 -1;42089 -1;42213 -1;42379 -1;42444 -1;42497 -1;42554 -1;42655 -1;42775 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10657 B12672.0;28189 B12672.61;28840 B12672.62;32771 B12672.17;33013 B12672.18;29412 B12672.41;30142 B12672.42;33972 B12672.69;34283 B12672.20;37107 B12672.66;37433 B12672.54;39335 B12672.21;39686 B12672.22;37638 B12672.73;37745 B12672.44;40085 B12672.23;40259 B12672.24;39174 B12672.59;41055 B12672.60;41174 B12672.70;41334 B12672.26;41258 B12672.45;41402 B12672.46;41959 B12672.71;42020 B12672.28;42089 B12672.67;42213 B12672.56;42379 B12672.29;42444 B12672.30;42497 B12672.65;42554 B12672.64;42655 B12672.31;42775 B12672.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10663 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-177421) 16777216, degreeTerms% "10663 1;10669 -1;18782 -1;20540 -1;20596 -1;21340 -1;27363 -1;29472 -1;29564 -1;31974 -1;28640 -1;30044 -1;32943 -1;34175 -1;37368 -1;37656 -1;39578 -1;40173 -1;28837 -1;33011 -1;30140 -1;34281 -1;37434 -1;39687 -1;37746 -1;40260 -1;41050 -1;41335 -1;41399 -1;42021 -1;42214 -1;42445 -1;42555 -1;42776 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10669 B12672.0;18782 B12672.63;20540 B12672.2;20596 B12672.34;21340 B12672.4;27363 B12672.50;29472 B12672.6;29564 B12672.36;31974 B12672.8;28640 B12672.58;30044 B12672.10;32943 B12672.38;34175 B12672.12;37368 B12672.52;37656 B12672.14;39578 B12672.40;40173 B12672.16;28837 B12672.62;33011 B12672.18;30140 B12672.42;34281 B12672.20;37434 B12672.54;39687 B12672.22;37746 B12672.44;40260 B12672.24;41050 B12672.60;41335 B12672.26;41399 B12672.46;42021 B12672.28;42214 B12672.56;42445 B12672.30;42555 B12672.64;42776 B12672.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10663 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-750493) 33554432, degreeTerms% "10663 1;10668 -1;19163 -1;20540 -1;21143 -1;21340 -1;27882 -1;29472 -1;31821 -1;31974 -1;27988 -1;30044 -1;33474 -1;34175 -1;35776 -1;37656 -1;39987 -1;40173 -1;32766 -1;33011 -1;33970 -1;34281 -1;39336 -1;39687 -1;40086 -1;40260 -1;41175 -1;41335 -1;41960 -1;42021 -1;42380 -1;42445 -1;42656 -1;42776 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10668 B12672.0;19163 B12672.1;20540 B12672.2;21143 B12672.3;21340 B12672.4;27882 B12672.5;29472 B12672.6;31821 B12672.7;31974 B12672.8;27988 B12672.9;30044 B12672.10;33474 B12672.11;34175 B12672.12;35776 B12672.13;37656 B12672.14;39987 B12672.15;40173 B12672.16;32766 B12672.17;33011 B12672.18;33970 B12672.19;34281 B12672.20;39336 B12672.21;39687 B12672.22;40086 B12672.23;40260 B12672.24;41175 B12672.25;41335 B12672.26;41960 B12672.27;42021 B12672.28;42380 B12672.29;42445 B12672.30;42656 B12672.31;42776 B12672.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10663 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-722527) 33554432, degreeTerms% "10663 1;10667 -1;19658 -1;20596 -1;21143 -1;21340 -1;29036 -1;29564 -1;31821 -1;31974 -1;32688 -1;32943 -1;33474 -1;34175 -1;39240 -1;39578 -1;39987 -1;40173 -1;29409 -1;30140 -1;33970 -1;34281 -1;37639 -1;37746 -1;40086 -1;40260 -1;41255 -1;41399 -1;41960 -1;42021 -1;42498 -1;42555 -1;42656 -1;42776 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10667 B12672.0;19658 B12672.33;20596 B12672.34;21143 B12672.3;21340 B12672.4;29036 B12672.72;29564 B12672.36;31821 B12672.7;31974 B12672.8;32688 B12672.37;32943 B12672.38;33474 B12672.11;34175 B12672.12;39240 B12672.39;39578 B12672.40;39987 B12672.15;40173 B12672.16;29409 B12672.41;30140 B12672.42;33970 B12672.19;34281 B12672.20;37639 B12672.73;37746 B12672.44;40086 B12672.23;40260 B12672.24;41255 B12672.45;41399 B12672.46;41960 B12672.27;42021 B12672.28;42498 B12672.65;42555 B12672.64;42656 B12672.31;42776 B12672.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10663 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-531199) 67108864, degreeTerms% "10663 1;10666 -1;25800 -1;27363 -1;27882 -1;29472 -1;29036 -1;29564 -1;31821 -1;31974 -1;33169 -1;37368 -1;35776 -1;37656 -1;39240 -1;39578 -1;39987 -1;40173 -1;37109 -1;37434 -1;39336 -1;39687 -1;37639 -1;37746 -1;40086 -1;40260 -1;42096 -1;42214 -1;42380 -1;42445 -1;42498 -1;42555 -1;42656 -1;42776 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10666 B12672.0;25800 B12672.49;27363 B12672.50;27882 B12672.5;29472 B12672.6;29036 B12672.72;29564 B12672.36;31821 B12672.7;31974 B12672.8;33169 B12672.51;37368 B12672.52;35776 B12672.13;37656 B12672.14;39240 B12672.39;39578 B12672.40;39987 B12672.15;40173 B12672.16;37109 B12672.66;37434 B12672.54;39336 B12672.21;39687 B12672.22;37639 B12672.73;37746 B12672.44;40086 B12672.23;40260 B12672.24;42096 B12672.67;42214 B12672.56;42380 B12672.29;42445 B12672.30;42498 B12672.65;42555 B12672.64;42656 B12672.31;42776 B12672.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10663 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2332491) 67108864, degreeTerms% "10663 1;10665 -1;26633 -1;28640 -1;27988 -1;30044 -1;32688 -1;32943 -1;33474 -1;34175 -1;33169 -1;37368 -1;35776 -1;37656 -1;39240 -1;39578 -1;39987 -1;40173 -1;39156 -1;41050 -1;41175 -1;41335 -1;41255 -1;41399 -1;41960 -1;42021 -1;42096 -1;42214 -1;42380 -1;42445 -1;42498 -1;42555 -1;42656 -1;42776 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10665 B12672.0;26633 B12672.57;28640 B12672.58;27988 B12672.9;30044 B12672.10;32688 B12672.37;32943 B12672.38;33474 B12672.11;34175 B12672.12;33169 B12672.51;37368 B12672.52;35776 B12672.13;37656 B12672.14;39240 B12672.39;39578 B12672.40;39987 B12672.15;40173 B12672.16;39156 B12672.59;41050 B12672.60;41175 B12672.25;41335 B12672.26;41255 B12672.45;41399 B12672.46;41960 B12672.27;42021 B12672.28;42096 B12672.67;42214 B12672.56;42380 B12672.29;42445 B12672.30;42498 B12672.65;42555 B12672.64;42656 B12672.31;42776 B12672.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10663 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-977765) 67108864, degreeTerms% "10663 1;10664 -1;28186 -1;28837 -1;32766 -1;33011 -1;29409 -1;30140 -1;33970 -1;34281 -1;37109 -1;37434 -1;39336 -1;39687 -1;37639 -1;37746 -1;40086 -1;40260 -1;39156 -1;41050 -1;41175 -1;41335 -1;41255 -1;41399 -1;41960 -1;42021 -1;42096 -1;42214 -1;42380 -1;42445 -1;42498 -1;42555 -1;42656 -1;42776 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10664 B12672.0;28186 B12672.61;28837 B12672.62;32766 B12672.17;33011 B12672.18;29409 B12672.41;30140 B12672.42;33970 B12672.19;34281 B12672.20;37109 B12672.66;37434 B12672.54;39336 B12672.21;39687 B12672.22;37639 B12672.73;37746 B12672.44;40086 B12672.23;40260 B12672.24;39156 B12672.59;41050 B12672.60;41175 B12672.25;41335 B12672.26;41255 B12672.45;41399 B12672.46;41960 B12672.27;42021 B12672.28;42096 B12672.67;42214 B12672.56;42380 B12672.29;42445 B12672.30;42498 B12672.65;42555 B12672.64;42656 B12672.31;42776 B12672.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10670 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-798571) 33554432, degreeTerms% "10670 1;10676 -1;18783 -1;20541 -1;20589 -1;21341 -1;27362 -1;29473 -1;29551 -1;31975 -1;28643 -1;30050 -1;32945 -1;34178 -1;37369 -1;37662 -1;39580 -1;40177 -1;28830 -1;33003 -1;30133 -1;34269 -1;37425 -1;39671 -1;37740 -1;40250 -1;41057 -1;41339 -1;41397 -1;42025 -1;42215 -1;42446 -1;42556 -1;42777 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10676 B12672.0;18783 B12672.63;20541 B12672.2;20589 B12672.34;21341 B12672.4;27362 B12672.74;29473 B12672.6;29551 B12672.36;31975 B12672.8;28643 B12672.58;30050 B12672.10;32945 B12672.38;34178 B12672.12;37369 B12672.52;37662 B12672.14;39580 B12672.40;40177 B12672.16;28830 B12672.62;33003 B12672.18;30133 B12672.42;34269 B12672.20;37425 B12672.75;39671 B12672.22;37740 B12672.44;40250 B12672.24;41057 B12672.60;41339 B12672.26;41397 B12672.76;42025 B12672.28;42215 B12672.56;42446 B12672.30;42556 B12672.48;42777 B12672.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10670 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-593269) 33554432, degreeTerms% "10670 1;10675 -1;19168 -1;20541 -1;21144 -1;21341 -1;27886 -1;29473 -1;31822 -1;31975 -1;27994 -1;30050 -1;33480 -1;34178 -1;35779 -1;37662 -1;39989 -1;40177 -1;32757 -1;33003 -1;33960 -1;34269 -1;39320 -1;39671 -1;40070 -1;40250 -1;41179 -1;41339 -1;41965 -1;42025 -1;42381 -1;42446 -1;42657 -1;42777 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10675 B12672.0;19168 B12672.1;20541 B12672.2;21144 B12672.3;21341 B12672.4;27886 B12672.5;29473 B12672.6;31822 B12672.7;31975 B12672.8;27994 B12672.9;30050 B12672.10;33480 B12672.11;34178 B12672.12;35779 B12672.13;37662 B12672.14;39989 B12672.15;40177 B12672.16;32757 B12672.17;33003 B12672.18;33960 B12672.19;34269 B12672.20;39320 B12672.21;39671 B12672.22;40070 B12672.23;40250 B12672.24;41179 B12672.70;41339 B12672.26;41965 B12672.71;42025 B12672.28;42381 B12672.29;42446 B12672.30;42657 B12672.31;42777 B12672.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10670 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-107241) 8388608, degreeTerms% "10670 1;10674 -1;19622 -1;20589 -1;21144 -1;21341 -1;29011 -1;29551 -1;31822 -1;31975 -1;32691 -1;32945 -1;33480 -1;34178 -1;39242 -1;39580 -1;39989 -1;40177 -1;29367 -1;30133 -1;33960 -1;34269 -1;37610 -1;37740 -1;40070 -1;40250 -1;41251 -1;41397 -1;41965 -1;42025 -1;42499 -1;42556 -1;42657 -1;42777 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10674 B12672.0;19622 B12672.33;20589 B12672.34;21144 B12672.3;21341 B12672.4;29011 B12672.35;29551 B12672.36;31822 B12672.7;31975 B12672.8;32691 B12672.37;32945 B12672.38;33480 B12672.11;34178 B12672.12;39242 B12672.39;39580 B12672.40;39989 B12672.15;40177 B12672.16;29367 B12672.41;30133 B12672.42;33960 B12672.19;34269 B12672.20;37610 B12672.43;37740 B12672.44;40070 B12672.23;40250 B12672.24;41251 B12672.45;41397 B12672.76;41965 B12672.71;42025 B12672.28;42499 B12672.47;42556 B12672.48;42657 B12672.31;42777 B12672.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10670 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-469787) 67108864, degreeTerms% "10670 1;10673 -1;25794 -1;27362 -1;27886 -1;29473 -1;29011 -1;29551 -1;31822 -1;31975 -1;33163 -1;37369 -1;35779 -1;37662 -1;39242 -1;39580 -1;39989 -1;40177 -1;37098 -1;37425 -1;39320 -1;39671 -1;37610 -1;37740 -1;40070 -1;40250 -1;42092 -1;42215 -1;42381 -1;42446 -1;42499 -1;42556 -1;42657 -1;42777 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10673 B12672.0;25794 B12672.49;27362 B12672.74;27886 B12672.5;29473 B12672.6;29011 B12672.35;29551 B12672.36;31822 B12672.7;31975 B12672.8;33163 B12672.51;37369 B12672.52;35779 B12672.13;37662 B12672.14;39242 B12672.39;39580 B12672.40;39989 B12672.15;40177 B12672.16;37098 B12672.66;37425 B12672.75;39320 B12672.21;39671 B12672.22;37610 B12672.43;37740 B12672.44;40070 B12672.23;40250 B12672.24;42092 B12672.67;42215 B12672.56;42381 B12672.29;42446 B12672.30;42499 B12672.47;42556 B12672.48;42657 B12672.31;42777 B12672.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10670 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-215467) 8388608, degreeTerms% "10670 1;10672 -1;26636 -1;28643 -1;27994 -1;30050 -1;32691 -1;32945 -1;33480 -1;34178 -1;33163 -1;37369 -1;35779 -1;37662 -1;39242 -1;39580 -1;39989 -1;40177 -1;39178 -1;41057 -1;41179 -1;41339 -1;41251 -1;41397 -1;41965 -1;42025 -1;42092 -1;42215 -1;42381 -1;42446 -1;42499 -1;42556 -1;42657 -1;42777 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10672 B12672.0;26636 B12672.57;28643 B12672.58;27994 B12672.9;30050 B12672.10;32691 B12672.37;32945 B12672.38;33480 B12672.11;34178 B12672.12;33163 B12672.51;37369 B12672.52;35779 B12672.13;37662 B12672.14;39242 B12672.39;39580 B12672.40;39989 B12672.15;40177 B12672.16;39178 B12672.59;41057 B12672.60;41179 B12672.70;41339 B12672.26;41251 B12672.45;41397 B12672.76;41965 B12672.71;42025 B12672.28;42092 B12672.67;42215 B12672.56;42381 B12672.29;42446 B12672.30;42499 B12672.47;42556 B12672.48;42657 B12672.31;42777 B12672.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10670 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1282941) 67108864, degreeTerms% "10670 1;10671 -1;28179 -1;28830 -1;32757 -1;33003 -1;29367 -1;30133 -1;33960 -1;34269 -1;37098 -1;37425 -1;39320 -1;39671 -1;37610 -1;37740 -1;40070 -1;40250 -1;39178 -1;41057 -1;41179 -1;41339 -1;41251 -1;41397 -1;41965 -1;42025 -1;42092 -1;42215 -1;42381 -1;42446 -1;42499 -1;42556 -1;42657 -1;42777 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10671 B12672.0;28179 B12672.61;28830 B12672.62;32757 B12672.17;33003 B12672.18;29367 B12672.41;30133 B12672.42;33960 B12672.19;34269 B12672.20;37098 B12672.66;37425 B12672.75;39320 B12672.21;39671 B12672.22;37610 B12672.43;37740 B12672.44;40070 B12672.23;40250 B12672.24;39178 B12672.59;41057 B12672.60;41179 B12672.70;41339 B12672.26;41251 B12672.45;41397 B12672.76;41965 B12672.71;42025 B12672.28;42092 B12672.67;42215 B12672.56;42381 B12672.29;42446 B12672.30;42499 B12672.47;42556 B12672.48;42657 B12672.31;42777 B12672.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10677 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-816055) 67108864, degreeTerms% "10677 1;10683 -1;18784 -1;20542 -1;20593 -1;21343 -1;27364 -1;29474 -1;29560 -1;31977 -1;28641 -1;30048 -1;32944 -1;34177 -1;37371 -1;37664 -1;39581 -1;40178 -1;28834 -1;33007 -1;30137 -1;34274 -1;37430 -1;39677 -1;37743 -1;40254 -1;41056 -1;41338 -1;41395 -1;42024 -1;42216 -1;42447 -1;42557 -1;42778 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10683 B12672.0;18784 B12672.63;20542 B12672.2;20593 B12672.34;21343 B12672.4;27364 B12672.50;29474 B12672.6;29560 B12672.36;31977 B12672.8;28641 B12672.58;30048 B12672.10;32944 B12672.38;34177 B12672.12;37371 B12672.52;37664 B12672.14;39581 B12672.40;40178 B12672.16;28834 B12672.62;33007 B12672.18;30137 B12672.42;34274 B12672.20;37430 B12672.54;39677 B12672.22;37743 B12672.44;40254 B12672.24;41056 B12672.60;41338 B12672.26;41395 B12672.46;42024 B12672.28;42216 B12672.56;42447 B12672.30;42557 B12672.64;42778 B12672.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows12704
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12720

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10677 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-481193) 16777216, degreeTerms% "10677 1;10682 -1;19169 -1;20542 -1;21145 -1;21343 -1;27888 -1;29474 -1;31824 -1;31977 -1;27992 -1;30048 -1;33478 -1;34177 -1;35781 -1;37664 -1;39990 -1;40178 -1;32762 -1;33007 -1;33966 -1;34274 -1;39326 -1;39677 -1;40076 -1;40254 -1;41178 -1;41338 -1;41964 -1;42024 -1;42382 -1;42447 -1;42658 -1;42778 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10682 B12672.0;19169 B12672.1;20542 B12672.2;21145 B12672.3;21343 B12672.4;27888 B12672.5;29474 B12672.6;31824 B12672.7;31977 B12672.8;27992 B12672.9;30048 B12672.10;33478 B12672.11;34177 B12672.12;35781 B12672.13;37664 B12672.14;39990 B12672.15;40178 B12672.16;32762 B12672.17;33007 B12672.18;33966 B12672.19;34274 B12672.20;39326 B12672.21;39677 B12672.22;40076 B12672.23;40254 B12672.24;41178 B12672.70;41338 B12672.26;41964 B12672.71;42024 B12672.28;42382 B12672.29;42447 B12672.30;42658 B12672.31;42778 B12672.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10677 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (45639) 33554432, degreeTerms% "10677 1;10681 -1;19630 -1;20593 -1;21145 -1;21343 -1;29032 -1;29560 -1;31824 -1;31977 -1;32689 -1;32944 -1;33478 -1;34177 -1;39243 -1;39581 -1;39990 -1;40178 -1;29384 -1;30137 -1;33966 -1;34274 -1;37634 -1;37743 -1;40076 -1;40254 -1;41246 -1;41395 -1;41964 -1;42024 -1;42500 -1;42557 -1;42658 -1;42778 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10681 B12672.0;19630 B12672.33;20593 B12672.34;21145 B12672.3;21343 B12672.4;29032 B12672.35;29560 B12672.36;31824 B12672.7;31977 B12672.8;32689 B12672.37;32944 B12672.38;33478 B12672.11;34177 B12672.12;39243 B12672.39;39581 B12672.40;39990 B12672.15;40178 B12672.16;29384 B12672.41;30137 B12672.42;33966 B12672.19;34274 B12672.20;37634 B12672.43;37743 B12672.44;40076 B12672.23;40254 B12672.24;41246 B12672.45;41395 B12672.46;41964 B12672.71;42024 B12672.28;42500 B12672.65;42557 B12672.64;42658 B12672.31;42778 B12672.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10677 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (950189) 67108864, degreeTerms% "10677 1;10680 -1;25801 -1;27364 -1;27888 -1;29474 -1;29032 -1;29560 -1;31824 -1;31977 -1;33166 -1;37371 -1;35781 -1;37664 -1;39243 -1;39581 -1;39990 -1;40178 -1;37114 -1;37430 -1;39326 -1;39677 -1;37634 -1;37743 -1;40076 -1;40254 -1;42095 -1;42216 -1;42382 -1;42447 -1;42500 -1;42557 -1;42658 -1;42778 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10680 B12672.0;25801 B12672.49;27364 B12672.50;27888 B12672.5;29474 B12672.6;29032 B12672.35;29560 B12672.36;31824 B12672.7;31977 B12672.8;33166 B12672.51;37371 B12672.52;35781 B12672.13;37664 B12672.14;39243 B12672.39;39581 B12672.40;39990 B12672.15;40178 B12672.16;37114 B12672.66;37430 B12672.54;39326 B12672.21;39677 B12672.22;37634 B12672.43;37743 B12672.44;40076 B12672.23;40254 B12672.24;42095 B12672.67;42216 B12672.56;42382 B12672.29;42447 B12672.30;42500 B12672.65;42557 B12672.64;42658 B12672.31;42778 B12672.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10677 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-418081) 67108864, degreeTerms% "10677 1;10679 -1;26610 -1;28641 -1;27992 -1;30048 -1;32689 -1;32944 -1;33478 -1;34177 -1;33166 -1;37371 -1;35781 -1;37664 -1;39243 -1;39581 -1;39990 -1;40178 -1;39139 -1;41056 -1;41178 -1;41338 -1;41246 -1;41395 -1;41964 -1;42024 -1;42095 -1;42216 -1;42382 -1;42447 -1;42500 -1;42557 -1;42658 -1;42778 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10679 B12672.0;26610 B12672.57;28641 B12672.58;27992 B12672.9;30048 B12672.10;32689 B12672.37;32944 B12672.38;33478 B12672.11;34177 B12672.12;33166 B12672.51;37371 B12672.52;35781 B12672.13;37664 B12672.14;39243 B12672.39;39581 B12672.40;39990 B12672.15;40178 B12672.16;39139 B12672.59;41056 B12672.60;41178 B12672.70;41338 B12672.26;41246 B12672.45;41395 B12672.46;41964 B12672.71;42024 B12672.28;42095 B12672.67;42216 B12672.56;42382 B12672.29;42447 B12672.30;42500 B12672.65;42557 B12672.64;42658 B12672.31;42778 B12672.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10677 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2183503) 67108864, degreeTerms% "10677 1;10678 -1;28183 -1;28834 -1;32762 -1;33007 -1;29384 -1;30137 -1;33966 -1;34274 -1;37114 -1;37430 -1;39326 -1;39677 -1;37634 -1;37743 -1;40076 -1;40254 -1;39139 -1;41056 -1;41178 -1;41338 -1;41246 -1;41395 -1;41964 -1;42024 -1;42095 -1;42216 -1;42382 -1;42447 -1;42500 -1;42557 -1;42658 -1;42778 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10678 B12672.0;28183 B12672.61;28834 B12672.62;32762 B12672.17;33007 B12672.18;29384 B12672.41;30137 B12672.42;33966 B12672.19;34274 B12672.20;37114 B12672.66;37430 B12672.54;39326 B12672.21;39677 B12672.22;37634 B12672.43;37743 B12672.44;40076 B12672.23;40254 B12672.24;39139 B12672.59;41056 B12672.60;41178 B12672.70;41338 B12672.26;41246 B12672.45;41395 B12672.46;41964 B12672.71;42024 B12672.28;42095 B12672.67;42216 B12672.56;42382 B12672.29;42447 B12672.30;42500 B12672.65;42557 B12672.64;42658 B12672.31;42778 B12672.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10684 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-205285) 33554432, degreeTerms% "10684 1;10690 -1;18785 -1;20543 -1;20597 -1;21344 -1;27370 -1;29481 -1;29566 -1;31979 -1;28644 -1;30058 -1;32947 -1;34180 -1;37379 -1;37683 -1;39584 -1;40179 -1;28835 -1;33009 -1;30139 -1;34280 -1;37436 -1;39690 -1;37749 -1;40263 -1;41049 -1;41340 -1;41398 -1;42026 -1;42217 -1;42448 -1;42558 -1;42779 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10690 B12672.0;18785 B12672.63;20543 B12672.2;20597 B12672.34;21344 B12672.4;27370 B12672.50;29481 B12672.6;29566 B12672.36;31979 B12672.8;28644 B12672.58;30058 B12672.10;32947 B12672.38;34180 B12672.12;37379 B12672.52;37683 B12672.14;39584 B12672.40;40179 B12672.16;28835 B12672.62;33009 B12672.18;30139 B12672.42;34280 B12672.20;37436 B12672.54;39690 B12672.22;37749 B12672.44;40263 B12672.24;41049 B12672.60;41340 B12672.26;41398 B12672.46;42026 B12672.28;42217 B12672.56;42448 B12672.30;42558 B12672.64;42779 B12672.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10684 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1893) 33554432, degreeTerms% "10684 1;10689 -1;19170 -1;20543 -1;21147 -1;21344 -1;27906 -1;29481 -1;31832 -1;31979 -1;28003 -1;30058 -1;33482 -1;34180 -1;35791 -1;37683 -1;39991 -1;40179 -1;32764 -1;33009 -1;33968 -1;34280 -1;39339 -1;39690 -1;40089 -1;40263 -1;41174 -1;41340 -1;41959 -1;42026 -1;42383 -1;42448 -1;42659 -1;42779 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10689 B12672.0;19170 B12672.1;20543 B12672.2;21147 B12672.3;21344 B12672.4;27906 B12672.5;29481 B12672.6;31832 B12672.7;31979 B12672.8;28003 B12672.9;30058 B12672.10;33482 B12672.11;34180 B12672.12;35791 B12672.13;37683 B12672.14;39991 B12672.15;40179 B12672.16;32764 B12672.17;33009 B12672.18;33968 B12672.19;34280 B12672.20;39339 B12672.21;39690 B12672.22;40089 B12672.23;40263 B12672.24;41174 B12672.25;41340 B12672.26;41959 B12672.27;42026 B12672.28;42383 B12672.29;42448 B12672.30;42659 B12672.31;42779 B12672.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10684 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-444341) 67108864, degreeTerms% "10684 1;10688 -1;19659 -1;20597 -1;21147 -1;21344 -1;29037 -1;29566 -1;31832 -1;31979 -1;32693 -1;32947 -1;33482 -1;34180 -1;39246 -1;39584 -1;39991 -1;40179 -1;29407 -1;30139 -1;33968 -1;34280 -1;37641 -1;37749 -1;40089 -1;40263 -1;41254 -1;41398 -1;41959 -1;42026 -1;42501 -1;42558 -1;42659 -1;42779 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10688 B12672.0;19659 B12672.33;20597 B12672.34;21147 B12672.3;21344 B12672.4;29037 B12672.72;29566 B12672.36;31832 B12672.7;31979 B12672.8;32693 B12672.37;32947 B12672.38;33482 B12672.11;34180 B12672.12;39246 B12672.39;39584 B12672.40;39991 B12672.15;40179 B12672.16;29407 B12672.41;30139 B12672.42;33968 B12672.19;34280 B12672.20;37641 B12672.73;37749 B12672.44;40089 B12672.23;40263 B12672.24;41254 B12672.45;41398 B12672.46;41959 B12672.27;42026 B12672.28;42501 B12672.65;42558 B12672.64;42659 B12672.31;42779 B12672.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10684 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (695435) 67108864, degreeTerms% "10684 1;10687 -1;25835 -1;27370 -1;27906 -1;29481 -1;29037 -1;29566 -1;31832 -1;31979 -1;33221 -1;37379 -1;35791 -1;37683 -1;39246 -1;39584 -1;39991 -1;40179 -1;37121 -1;37436 -1;39339 -1;39690 -1;37641 -1;37749 -1;40089 -1;40263 -1;42130 -1;42217 -1;42383 -1;42448 -1;42501 -1;42558 -1;42659 -1;42779 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10687 B12672.0;25835 B12672.49;27370 B12672.50;27906 B12672.5;29481 B12672.6;29037 B12672.72;29566 B12672.36;31832 B12672.7;31979 B12672.8;33221 B12672.51;37379 B12672.52;35791 B12672.13;37683 B12672.14;39246 B12672.39;39584 B12672.40;39991 B12672.15;40179 B12672.16;37121 B12672.66;37436 B12672.54;39339 B12672.21;39690 B12672.22;37641 B12672.73;37749 B12672.44;40089 B12672.23;40263 B12672.24;42130 B12672.67;42217 B12672.56;42383 B12672.29;42448 B12672.30;42501 B12672.65;42558 B12672.64;42659 B12672.31;42779 B12672.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10684 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (506041) 67108864, degreeTerms% "10684 1;10686 -1;26642 -1;28644 -1;28003 -1;30058 -1;32693 -1;32947 -1;33482 -1;34180 -1;33221 -1;37379 -1;35791 -1;37683 -1;39246 -1;39584 -1;39991 -1;40179 -1;39153 -1;41049 -1;41174 -1;41340 -1;41254 -1;41398 -1;41959 -1;42026 -1;42130 -1;42217 -1;42383 -1;42448 -1;42501 -1;42558 -1;42659 -1;42779 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10686 B12672.0;26642 B12672.57;28644 B12672.58;28003 B12672.9;30058 B12672.10;32693 B12672.37;32947 B12672.38;33482 B12672.11;34180 B12672.12;33221 B12672.51;37379 B12672.52;35791 B12672.13;37683 B12672.14;39246 B12672.39;39584 B12672.40;39991 B12672.15;40179 B12672.16;39153 B12672.59;41049 B12672.60;41174 B12672.25;41340 B12672.26;41254 B12672.45;41398 B12672.46;41959 B12672.27;42026 B12672.28;42130 B12672.67;42217 B12672.56;42383 B12672.29;42448 B12672.30;42501 B12672.65;42558 B12672.64;42659 B12672.31;42779 B12672.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10684 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (42847) 16777216, degreeTerms% "10684 1;10685 -1;28184 -1;28835 -1;32764 -1;33009 -1;29407 -1;30139 -1;33968 -1;34280 -1;37121 -1;37436 -1;39339 -1;39690 -1;37641 -1;37749 -1;40089 -1;40263 -1;39153 -1;41049 -1;41174 -1;41340 -1;41254 -1;41398 -1;41959 -1;42026 -1;42130 -1;42217 -1;42383 -1;42448 -1;42501 -1;42558 -1;42659 -1;42779 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10685 B12672.0;28184 B12672.61;28835 B12672.62;32764 B12672.17;33009 B12672.18;29407 B12672.41;30139 B12672.42;33968 B12672.19;34280 B12672.20;37121 B12672.66;37436 B12672.54;39339 B12672.21;39690 B12672.22;37641 B12672.73;37749 B12672.44;40089 B12672.23;40263 B12672.24;39153 B12672.59;41049 B12672.60;41174 B12672.25;41340 B12672.26;41254 B12672.45;41398 B12672.46;41959 B12672.27;42026 B12672.28;42130 B12672.67;42217 B12672.56;42383 B12672.29;42448 B12672.30;42501 B12672.65;42558 B12672.64;42659 B12672.31;42779 B12672.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10691 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-792145) 67108864, degreeTerms% "10691 1;10697 -1;18786 -1;20545 -1;20590 -1;21345 -1;27368 -1;29482 -1;29552 -1;31980 -1;28647 -1;30062 -1;32949 -1;34183 -1;37380 -1;37686 -1;39586 -1;40183 -1;28828 -1;33002 -1;30132 -1;34268 -1;37427 -1;39672 -1;37741 -1;40251 -1;41052 -1;41344 -1;41396 -1;42029 -1;42218 -1;42449 -1;42557 -1;42780 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10697 B12672.0;18786 B12672.63;20545 B12672.2;20590 B12672.34;21345 B12672.4;27368 B12672.74;29482 B12672.6;29552 B12672.36;31980 B12672.8;28647 B12672.58;30062 B12672.10;32949 B12672.38;34183 B12672.12;37380 B12672.52;37686 B12672.14;39586 B12672.40;40183 B12672.16;28828 B12672.62;33002 B12672.18;30132 B12672.42;34268 B12672.20;37427 B12672.75;39672 B12672.22;37741 B12672.44;40251 B12672.24;41052 B12672.60;41344 B12672.26;41396 B12672.76;42029 B12672.28;42218 B12672.56;42449 B12672.30;42557 B12672.48;42780 B12672.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10691 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1827439) 67108864, degreeTerms% "10691 1;10696 -1;19175 -1;20545 -1;21149 -1;21345 -1;27910 -1;29482 -1;31833 -1;31980 -1;28009 -1;30062 -1;33488 -1;34183 -1;35794 -1;37686 -1;39993 -1;40183 -1;32755 -1;33002 -1;33958 -1;34268 -1;39321 -1;39672 -1;40071 -1;40251 -1;41177 -1;41344 -1;41963 -1;42029 -1;42384 -1;42449 -1;42660 -1;42780 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10696 B12672.0;19175 B12672.1;20545 B12672.2;21149 B12672.3;21345 B12672.4;27910 B12672.5;29482 B12672.6;31833 B12672.7;31980 B12672.8;28009 B12672.9;30062 B12672.10;33488 B12672.11;34183 B12672.12;35794 B12672.13;37686 B12672.14;39993 B12672.15;40183 B12672.16;32755 B12672.17;33002 B12672.18;33958 B12672.19;34268 B12672.20;39321 B12672.21;39672 B12672.22;40071 B12672.23;40251 B12672.24;41177 B12672.25;41344 B12672.26;41963 B12672.27;42029 B12672.28;42384 B12672.29;42449 B12672.30;42660 B12672.31;42780 B12672.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10691 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-656063) 33554432, degreeTerms% "10691 1;10695 -1;19623 -1;20590 -1;21149 -1;21345 -1;29013 -1;29552 -1;31833 -1;31980 -1;32696 -1;32949 -1;33488 -1;34183 -1;39248 -1;39586 -1;39993 -1;40183 -1;29365 -1;30132 -1;33958 -1;34268 -1;37612 -1;37741 -1;40071 -1;40251 -1;41250 -1;41396 -1;41963 -1;42029 -1;42500 -1;42557 -1;42660 -1;42780 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10695 B12672.0;19623 B12672.33;20590 B12672.34;21149 B12672.3;21345 B12672.4;29013 B12672.35;29552 B12672.36;31833 B12672.7;31980 B12672.8;32696 B12672.37;32949 B12672.38;33488 B12672.11;34183 B12672.12;39248 B12672.39;39586 B12672.40;39993 B12672.15;40183 B12672.16;29365 B12672.41;30132 B12672.42;33958 B12672.19;34268 B12672.20;37612 B12672.43;37741 B12672.44;40071 B12672.23;40251 B12672.24;41250 B12672.45;41396 B12672.76;41963 B12672.27;42029 B12672.28;42500 B12672.47;42557 B12672.48;42660 B12672.31;42780 B12672.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10691 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-457955) 33554432, degreeTerms% "10691 1;10694 -1;25808 -1;27368 -1;27910 -1;29482 -1;29013 -1;29552 -1;31833 -1;31980 -1;33188 -1;37380 -1;35794 -1;37686 -1;39248 -1;39586 -1;39993 -1;40183 -1;37101 -1;37427 -1;39321 -1;39672 -1;37612 -1;37741 -1;40071 -1;40251 -1;42119 -1;42218 -1;42384 -1;42449 -1;42500 -1;42557 -1;42660 -1;42780 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10694 B12672.0;25808 B12672.49;27368 B12672.74;27910 B12672.5;29482 B12672.6;29013 B12672.35;29552 B12672.36;31833 B12672.7;31980 B12672.8;33188 B12672.51;37380 B12672.52;35794 B12672.13;37686 B12672.14;39248 B12672.39;39586 B12672.40;39993 B12672.15;40183 B12672.16;37101 B12672.66;37427 B12672.75;39321 B12672.21;39672 B12672.22;37612 B12672.43;37741 B12672.44;40071 B12672.23;40251 B12672.24;42119 B12672.67;42218 B12672.56;42384 B12672.29;42449 B12672.30;42500 B12672.47;42557 B12672.48;42660 B12672.31;42780 B12672.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10691 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2311817) 67108864, degreeTerms% "10691 1;10693 -1;26645 -1;28647 -1;28009 -1;30062 -1;32696 -1;32949 -1;33488 -1;34183 -1;33188 -1;37380 -1;35794 -1;37686 -1;39248 -1;39586 -1;39993 -1;40183 -1;39160 -1;41052 -1;41177 -1;41344 -1;41250 -1;41396 -1;41963 -1;42029 -1;42119 -1;42218 -1;42384 -1;42449 -1;42500 -1;42557 -1;42660 -1;42780 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10693 B12672.0;26645 B12672.57;28647 B12672.58;28009 B12672.9;30062 B12672.10;32696 B12672.37;32949 B12672.38;33488 B12672.11;34183 B12672.12;33188 B12672.51;37380 B12672.52;35794 B12672.13;37686 B12672.14;39248 B12672.39;39586 B12672.40;39993 B12672.15;40183 B12672.16;39160 B12672.59;41052 B12672.60;41177 B12672.25;41344 B12672.26;41250 B12672.45;41396 B12672.76;41963 B12672.27;42029 B12672.28;42119 B12672.67;42218 B12672.56;42384 B12672.29;42449 B12672.30;42500 B12672.47;42557 B12672.48;42660 B12672.31;42780 B12672.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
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

end EN.Certificate.ReplayDegreeRows.Rows12720
end
end

/- ENReplay.Batches.Degree.B0199 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows12736

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10691 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-27647) 16777216, degreeTerms% "10691 1;10692 -1;28177 -1;28828 -1;32755 -1;33002 -1;29365 -1;30132 -1;33958 -1;34268 -1;37101 -1;37427 -1;39321 -1;39672 -1;37612 -1;37741 -1;40071 -1;40251 -1;39160 -1;41052 -1;41177 -1;41344 -1;41250 -1;41396 -1;41963 -1;42029 -1;42119 -1;42218 -1;42384 -1;42449 -1;42500 -1;42557 -1;42660 -1;42780 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10692 B12672.0;28177 B12672.61;28828 B12672.62;32755 B12672.17;33002 B12672.18;29365 B12672.41;30132 B12672.42;33958 B12672.19;34268 B12672.20;37101 B12672.66;37427 B12672.75;39321 B12672.21;39672 B12672.22;37612 B12672.43;37741 B12672.44;40071 B12672.23;40251 B12672.24;39160 B12672.59;41052 B12672.60;41177 B12672.25;41344 B12672.26;41250 B12672.45;41396 B12672.76;41963 B12672.27;42029 B12672.28;42119 B12672.67;42218 B12672.56;42384 B12672.29;42449 B12672.30;42500 B12672.47;42557 B12672.48;42660 B12672.31;42780 B12672.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10698 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-252313) 16777216, degreeTerms% "10698 1;10704 -1;18787 -1;20546 -1;20594 -1;21346 -1;27372 -1;29483 -1;29561 -1;31981 -1;28645 -1;30060 -1;32948 -1;34182 -1;37382 -1;37688 -1;39587 -1;40184 -1;28832 -1;33006 -1;30136 -1;34273 -1;37431 -1;39678 -1;37744 -1;40255 -1;41051 -1;41343 -1;41394 -1;42028 -1;42219 -1;42450 -1;42559 -1;42781 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10704 B12672.0;18787 B12672.63;20546 B12672.2;20594 B12672.34;21346 B12672.4;27372 B12672.50;29483 B12672.6;29561 B12672.36;31981 B12672.8;28645 B12672.58;30060 B12672.10;32948 B12672.38;34182 B12672.12;37382 B12672.52;37688 B12672.14;39587 B12672.40;40184 B12672.16;28832 B12672.62;33006 B12672.18;30136 B12672.42;34273 B12672.20;37431 B12672.54;39678 B12672.22;37744 B12672.44;40255 B12672.24;41051 B12672.60;41343 B12672.26;41394 B12672.46;42028 B12672.28;42219 B12672.56;42450 B12672.30;42559 B12672.48;42781 B12672.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10698 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-994465) 67108864, degreeTerms% "10698 1;10703 -1;19176 -1;20546 -1;21150 -1;21346 -1;27912 -1;29483 -1;31835 -1;31981 -1;28007 -1;30060 -1;33486 -1;34182 -1;35796 -1;37688 -1;39994 -1;40184 -1;32760 -1;33006 -1;33964 -1;34273 -1;39327 -1;39678 -1;40077 -1;40255 -1;41176 -1;41343 -1;41962 -1;42028 -1;42385 -1;42450 -1;42661 -1;42781 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10703 B12672.0;19176 B12672.1;20546 B12672.2;21150 B12672.3;21346 B12672.4;27912 B12672.5;29483 B12672.6;31835 B12672.7;31981 B12672.8;28007 B12672.9;30060 B12672.10;33486 B12672.11;34182 B12672.12;35796 B12672.13;37688 B12672.14;39994 B12672.15;40184 B12672.16;32760 B12672.17;33006 B12672.18;33964 B12672.19;34273 B12672.20;39327 B12672.21;39678 B12672.22;40077 B12672.23;40255 B12672.24;41176 B12672.25;41343 B12672.26;41962 B12672.27;42028 B12672.28;42385 B12672.29;42450 B12672.30;42661 B12672.31;42781 B12672.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10698 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-941997) 33554432, degreeTerms% "10698 1;10702 -1;19631 -1;20594 -1;21150 -1;21346 -1;29034 -1;29561 -1;31835 -1;31981 -1;32694 -1;32948 -1;33486 -1;34182 -1;39249 -1;39587 -1;39994 -1;40184 -1;29382 -1;30136 -1;33964 -1;34273 -1;37636 -1;37744 -1;40077 -1;40255 -1;41245 -1;41394 -1;41962 -1;42028 -1;42502 -1;42559 -1;42661 -1;42781 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10702 B12672.0;19631 B12672.33;20594 B12672.34;21150 B12672.3;21346 B12672.4;29034 B12672.35;29561 B12672.36;31835 B12672.7;31981 B12672.8;32694 B12672.37;32948 B12672.38;33486 B12672.11;34182 B12672.12;39249 B12672.39;39587 B12672.40;39994 B12672.15;40184 B12672.16;29382 B12672.41;30136 B12672.42;33964 B12672.19;34273 B12672.20;37636 B12672.43;37744 B12672.44;40077 B12672.23;40255 B12672.24;41245 B12672.45;41394 B12672.46;41962 B12672.27;42028 B12672.28;42502 B12672.47;42559 B12672.48;42661 B12672.31;42781 B12672.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10698 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-813931) 67108864, degreeTerms% "10698 1;10701 -1;25836 -1;27372 -1;27912 -1;29483 -1;29034 -1;29561 -1;31835 -1;31981 -1;33209 -1;37382 -1;35796 -1;37688 -1;39249 -1;39587 -1;39994 -1;40184 -1;37124 -1;37431 -1;39327 -1;39678 -1;37636 -1;37744 -1;40077 -1;40255 -1;42127 -1;42219 -1;42385 -1;42450 -1;42502 -1;42559 -1;42661 -1;42781 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10701 B12672.0;25836 B12672.49;27372 B12672.50;27912 B12672.5;29483 B12672.6;29034 B12672.35;29561 B12672.36;31835 B12672.7;31981 B12672.8;33209 B12672.51;37382 B12672.52;35796 B12672.13;37688 B12672.14;39249 B12672.39;39587 B12672.40;39994 B12672.15;40184 B12672.16;37124 B12672.66;37431 B12672.54;39327 B12672.21;39678 B12672.22;37636 B12672.43;37744 B12672.44;40077 B12672.23;40255 B12672.24;42127 B12672.67;42219 B12672.56;42385 B12672.29;42450 B12672.30;42502 B12672.47;42559 B12672.48;42661 B12672.31;42781 B12672.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10698 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-986345) 67108864, degreeTerms% "10698 1;10700 -1;26612 -1;28645 -1;28007 -1;30060 -1;32694 -1;32948 -1;33486 -1;34182 -1;33209 -1;37382 -1;35796 -1;37688 -1;39249 -1;39587 -1;39994 -1;40184 -1;39136 -1;41051 -1;41176 -1;41343 -1;41245 -1;41394 -1;41962 -1;42028 -1;42127 -1;42219 -1;42385 -1;42450 -1;42502 -1;42559 -1;42661 -1;42781 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10700 B12672.0;26612 B12672.57;28645 B12672.58;28007 B12672.9;30060 B12672.10;32694 B12672.37;32948 B12672.38;33486 B12672.11;34182 B12672.12;33209 B12672.51;37382 B12672.52;35796 B12672.13;37688 B12672.14;39249 B12672.39;39587 B12672.40;39994 B12672.15;40184 B12672.16;39136 B12672.59;41051 B12672.60;41176 B12672.25;41343 B12672.26;41245 B12672.45;41394 B12672.46;41962 B12672.27;42028 B12672.28;42127 B12672.67;42219 B12672.56;42385 B12672.29;42450 B12672.30;42502 B12672.47;42559 B12672.48;42661 B12672.31;42781 B12672.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10698 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1141797) 67108864, degreeTerms% "10698 1;10699 -1;28181 -1;28832 -1;32760 -1;33006 -1;29382 -1;30136 -1;33964 -1;34273 -1;37124 -1;37431 -1;39327 -1;39678 -1;37636 -1;37744 -1;40077 -1;40255 -1;39136 -1;41051 -1;41176 -1;41343 -1;41245 -1;41394 -1;41962 -1;42028 -1;42127 -1;42219 -1;42385 -1;42450 -1;42502 -1;42559 -1;42661 -1;42781 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10699 B12672.0;28181 B12672.61;28832 B12672.62;32760 B12672.17;33006 B12672.18;29382 B12672.41;30136 B12672.42;33964 B12672.19;34273 B12672.20;37124 B12672.66;37431 B12672.54;39327 B12672.21;39678 B12672.22;37636 B12672.43;37744 B12672.44;40077 B12672.23;40255 B12672.24;39136 B12672.59;41051 B12672.60;41176 B12672.25;41343 B12672.26;41245 B12672.45;41394 B12672.46;41962 B12672.27;42028 B12672.28;42127 B12672.67;42219 B12672.56;42385 B12672.29;42450 B12672.30;42502 B12672.47;42559 B12672.48;42661 B12672.31;42781 B12672.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10705 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1408863) 67108864, degreeTerms% "10705 1;10711 -1;18788 -1;20547 -1;20587 -1;21347 -1;27365 -1;29485 -1;29548 -1;31983 -1;28653 -1;30065 -1;32955 -1;34192 -1;37384 -1;37692 -1;39595 -1;40197 -1;28826 -1;33000 -1;30130 -1;34265 -1;37422 -1;39668 -1;37738 -1;40247 -1;41064 -1;41354 -1;41392 -1;42030 -1;42220 -1;42451 -1;42554 -1;42782 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10711 B12672.0;18788 B12672.63;20547 B12672.2;20587 B12672.34;21347 B12672.4;27365 B12672.74;29485 B12672.6;29548 B12672.36;31983 B12672.8;28653 B12672.58;30065 B12672.77;32955 B12672.38;34192 B12672.12;37384 B12672.52;37692 B12672.14;39595 B12672.40;40197 B12672.16;28826 B12672.62;33000 B12672.18;30130 B12672.42;34265 B12672.20;37422 B12672.75;39668 B12672.22;37738 B12672.44;40247 B12672.24;41064 B12672.60;41354 B12672.26;41392 B12672.76;42030 B12672.78;42220 B12672.56;42451 B12672.30;42554 B12672.48;42782 B12672.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10705 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-758573) 67108864, degreeTerms% "10705 1;10710 -1;19195 -1;20547 -1;21155 -1;21347 -1;27928 -1;29485 -1;31837 -1;31983 -1;28030 -1;30065 -1;33515 -1;34192 -1;35812 -1;37692 -1;39998 -1;40197 -1;32753 -1;33000 -1;33954 -1;34265 -1;39317 -1;39668 -1;40067 -1;40247 -1;41184 -1;41354 -1;41973 -1;42030 -1;42386 -1;42451 -1;42662 -1;42782 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10710 B12672.0;19195 B12672.1;20547 B12672.2;21155 B12672.3;21347 B12672.4;27928 B12672.5;29485 B12672.6;31837 B12672.7;31983 B12672.8;28030 B12672.9;30065 B12672.77;33515 B12672.11;34192 B12672.12;35812 B12672.13;37692 B12672.14;39998 B12672.15;40197 B12672.16;32753 B12672.17;33000 B12672.18;33954 B12672.19;34265 B12672.20;39317 B12672.21;39668 B12672.22;40067 B12672.23;40247 B12672.24;41184 B12672.25;41354 B12672.26;41973 B12672.27;42030 B12672.78;42386 B12672.29;42451 B12672.30;42662 B12672.31;42782 B12672.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10705 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-884811) 33554432, degreeTerms% "10705 1;10709 -1;19615 -1;20587 -1;21155 -1;21347 -1;29003 -1;29548 -1;31837 -1;31983 -1;32705 -1;32955 -1;33515 -1;34192 -1;39257 -1;39595 -1;39998 -1;40197 -1;29358 -1;30130 -1;33954 -1;34265 -1;37602 -1;37738 -1;40067 -1;40247 -1;41249 -1;41392 -1;41973 -1;42030 -1;42497 -1;42554 -1;42662 -1;42782 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10709 B12672.0;19615 B12672.33;20587 B12672.34;21155 B12672.3;21347 B12672.4;29003 B12672.35;29548 B12672.36;31837 B12672.7;31983 B12672.8;32705 B12672.37;32955 B12672.38;33515 B12672.11;34192 B12672.12;39257 B12672.39;39595 B12672.40;39998 B12672.15;40197 B12672.16;29358 B12672.41;30130 B12672.42;33954 B12672.19;34265 B12672.20;37602 B12672.43;37738 B12672.44;40067 B12672.23;40247 B12672.24;41249 B12672.45;41392 B12672.76;41973 B12672.27;42030 B12672.78;42497 B12672.47;42554 B12672.48;42662 B12672.31;42782 B12672.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10705 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-300273) 33554432, degreeTerms% "10705 1;10708 -1;25802 -1;27365 -1;27928 -1;29485 -1;29003 -1;29548 -1;31837 -1;31983 -1;33182 -1;37384 -1;35812 -1;37692 -1;39257 -1;39595 -1;39998 -1;40197 -1;37097 -1;37422 -1;39317 -1;39668 -1;37602 -1;37738 -1;40067 -1;40247 -1;42116 -1;42220 -1;42386 -1;42451 -1;42497 -1;42554 -1;42662 -1;42782 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10708 B12672.0;25802 B12672.49;27365 B12672.74;27928 B12672.5;29485 B12672.6;29003 B12672.35;29548 B12672.36;31837 B12672.7;31983 B12672.8;33182 B12672.51;37384 B12672.52;35812 B12672.13;37692 B12672.14;39257 B12672.39;39595 B12672.40;39998 B12672.15;40197 B12672.16;37097 B12672.66;37422 B12672.75;39317 B12672.21;39668 B12672.22;37602 B12672.43;37738 B12672.44;40067 B12672.23;40247 B12672.24;42116 B12672.67;42220 B12672.56;42386 B12672.29;42451 B12672.30;42497 B12672.47;42554 B12672.48;42662 B12672.31;42782 B12672.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10705 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2941889) 67108864, degreeTerms% "10705 1;10707 -1;26651 -1;28653 -1;28030 -1;30065 -1;32705 -1;32955 -1;33515 -1;34192 -1;33182 -1;37384 -1;35812 -1;37692 -1;39257 -1;39595 -1;39998 -1;40197 -1;39188 -1;41064 -1;41184 -1;41354 -1;41249 -1;41392 -1;41973 -1;42030 -1;42116 -1;42220 -1;42386 -1;42451 -1;42497 -1;42554 -1;42662 -1;42782 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10707 B12672.0;26651 B12672.57;28653 B12672.58;28030 B12672.9;30065 B12672.77;32705 B12672.37;32955 B12672.38;33515 B12672.11;34192 B12672.12;33182 B12672.51;37384 B12672.52;35812 B12672.13;37692 B12672.14;39257 B12672.39;39595 B12672.40;39998 B12672.15;40197 B12672.16;39188 B12672.59;41064 B12672.60;41184 B12672.25;41354 B12672.26;41249 B12672.45;41392 B12672.76;41973 B12672.27;42030 B12672.78;42116 B12672.67;42220 B12672.56;42386 B12672.29;42451 B12672.30;42497 B12672.47;42554 B12672.48;42662 B12672.31;42782 B12672.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10705 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1380369) 67108864, degreeTerms% "10705 1;10706 -1;28175 -1;28826 -1;32753 -1;33000 -1;29358 -1;30130 -1;33954 -1;34265 -1;37097 -1;37422 -1;39317 -1;39668 -1;37602 -1;37738 -1;40067 -1;40247 -1;39188 -1;41064 -1;41184 -1;41354 -1;41249 -1;41392 -1;41973 -1;42030 -1;42116 -1;42220 -1;42386 -1;42451 -1;42497 -1;42554 -1;42662 -1;42782 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10706 B12672.0;28175 B12672.61;28826 B12672.62;32753 B12672.17;33000 B12672.18;29358 B12672.41;30130 B12672.42;33954 B12672.19;34265 B12672.20;37097 B12672.66;37422 B12672.75;39317 B12672.21;39668 B12672.22;37602 B12672.43;37738 B12672.44;40067 B12672.23;40247 B12672.24;39188 B12672.59;41064 B12672.60;41184 B12672.25;41354 B12672.26;41249 B12672.45;41392 B12672.76;41973 B12672.27;42030 B12672.78;42116 B12672.67;42220 B12672.56;42386 B12672.29;42451 B12672.30;42497 B12672.47;42554 B12672.48;42662 B12672.31;42782 B12672.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10712 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2455809) 67108864, degreeTerms% "10712 1;10718 -1;18789 -1;20548 -1;20588 -1;21349 -1;27369 -1;29486 -1;29550 -1;31985 -1;28650 -1;30064 -1;32953 -1;34190 -1;37386 -1;37694 -1;39596 -1;40198 -1;28827 -1;33001 -1;30131 -1;34266 -1;37424 -1;39669 -1;37739 -1;40248 -1;41061 -1;41353 -1;41393 -1;42031 -1;42221 -1;42452 -1;42555 -1;42783 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10718 B12672.0;18789 B12672.63;20548 B12672.2;20588 B12672.34;21349 B12672.4;27369 B12672.74;29486 B12672.6;29550 B12672.36;31985 B12672.8;28650 B12672.58;30064 B12672.77;32953 B12672.38;34190 B12672.12;37386 B12672.52;37694 B12672.14;39596 B12672.40;40198 B12672.16;28827 B12672.62;33001 B12672.18;30131 B12672.42;34266 B12672.20;37424 B12672.75;39669 B12672.22;37739 B12672.44;40248 B12672.24;41061 B12672.60;41353 B12672.26;41393 B12672.46;42031 B12672.28;42221 B12672.56;42452 B12672.30;42555 B12672.48;42783 B12672.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10712 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-669781) 16777216, degreeTerms% "10712 1;10717 -1;19196 -1;20548 -1;21156 -1;21349 -1;27930 -1;29486 -1;31839 -1;31985 -1;28027 -1;30064 -1;33510 -1;34190 -1;35815 -1;37694 -1;39999 -1;40198 -1;32754 -1;33001 -1;33955 -1;34266 -1;39318 -1;39669 -1;40068 -1;40248 -1;41181 -1;41353 -1;41970 -1;42031 -1;42387 -1;42452 -1;42663 -1;42783 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10717 B12672.0;19196 B12672.1;20548 B12672.2;21156 B12672.3;21349 B12672.4;27930 B12672.5;29486 B12672.6;31839 B12672.7;31985 B12672.8;28027 B12672.9;30064 B12672.77;33510 B12672.11;34190 B12672.12;35815 B12672.13;37694 B12672.14;39999 B12672.15;40198 B12672.16;32754 B12672.17;33001 B12672.18;33955 B12672.19;34266 B12672.20;39318 B12672.21;39669 B12672.22;40068 B12672.23;40248 B12672.24;41181 B12672.25;41353 B12672.26;41970 B12672.27;42031 B12672.28;42387 B12672.29;42452 B12672.30;42663 B12672.31;42783 B12672.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10712 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-538477) 16777216, degreeTerms% "10712 1;10716 -1;19616 -1;20588 -1;21156 -1;21349 -1;29006 -1;29550 -1;31839 -1;31985 -1;32700 -1;32953 -1;33510 -1;34190 -1;39258 -1;39596 -1;39999 -1;40198 -1;29360 -1;30131 -1;33955 -1;34266 -1;37605 -1;37739 -1;40068 -1;40248 -1;41244 -1;41393 -1;41970 -1;42031 -1;42498 -1;42555 -1;42663 -1;42783 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10716 B12672.0;19616 B12672.33;20588 B12672.34;21156 B12672.3;21349 B12672.4;29006 B12672.35;29550 B12672.36;31839 B12672.7;31985 B12672.8;32700 B12672.37;32953 B12672.38;33510 B12672.11;34190 B12672.12;39258 B12672.39;39596 B12672.40;39999 B12672.15;40198 B12672.16;29360 B12672.41;30131 B12672.42;33955 B12672.19;34266 B12672.20;37605 B12672.43;37739 B12672.44;40068 B12672.23;40248 B12672.24;41244 B12672.45;41393 B12672.46;41970 B12672.27;42031 B12672.28;42498 B12672.47;42555 B12672.48;42663 B12672.31;42783 B12672.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows12736
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12752

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10712 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1111369) 33554432, degreeTerms% "10712 1;10715 -1;25809 -1;27369 -1;27930 -1;29486 -1;29006 -1;29550 -1;31839 -1;31985 -1;33185 -1;37386 -1;35815 -1;37694 -1;39258 -1;39596 -1;39999 -1;40198 -1;37106 -1;37424 -1;39318 -1;39669 -1;37605 -1;37739 -1;40068 -1;40248 -1;42118 -1;42221 -1;42387 -1;42452 -1;42498 -1;42555 -1;42663 -1;42783 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10715 B12672.0;25809 B12672.49;27369 B12672.74;27930 B12672.5;29486 B12672.6;29006 B12672.35;29550 B12672.36;31839 B12672.7;31985 B12672.8;33185 B12672.51;37386 B12672.52;35815 B12672.13;37694 B12672.14;39258 B12672.39;39596 B12672.40;39999 B12672.15;40198 B12672.16;37106 B12672.66;37424 B12672.75;39318 B12672.21;39669 B12672.22;37605 B12672.43;37739 B12672.44;40068 B12672.23;40248 B12672.24;42118 B12672.67;42221 B12672.56;42387 B12672.29;42452 B12672.30;42498 B12672.47;42555 B12672.48;42663 B12672.31;42783 B12672.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10712 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1804649) 67108864, degreeTerms% "10712 1;10714 -1;26615 -1;28650 -1;28027 -1;30064 -1;32700 -1;32953 -1;33510 -1;34190 -1;33185 -1;37386 -1;35815 -1;37694 -1;39258 -1;39596 -1;39999 -1;40198 -1;39143 -1;41061 -1;41181 -1;41353 -1;41244 -1;41393 -1;41970 -1;42031 -1;42118 -1;42221 -1;42387 -1;42452 -1;42498 -1;42555 -1;42663 -1;42783 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10714 B12672.0;26615 B12672.57;28650 B12672.58;28027 B12672.9;30064 B12672.77;32700 B12672.37;32953 B12672.38;33510 B12672.11;34190 B12672.12;33185 B12672.51;37386 B12672.52;35815 B12672.13;37694 B12672.14;39258 B12672.39;39596 B12672.40;39999 B12672.15;40198 B12672.16;39143 B12672.59;41061 B12672.60;41181 B12672.25;41353 B12672.26;41244 B12672.45;41393 B12672.46;41970 B12672.27;42031 B12672.28;42118 B12672.67;42221 B12672.56;42387 B12672.29;42452 B12672.30;42498 B12672.47;42555 B12672.48;42663 B12672.31;42783 B12672.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10712 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1214067) 33554432, degreeTerms% "10712 1;10713 -1;28176 -1;28827 -1;32754 -1;33001 -1;29360 -1;30131 -1;33955 -1;34266 -1;37106 -1;37424 -1;39318 -1;39669 -1;37605 -1;37739 -1;40068 -1;40248 -1;39143 -1;41061 -1;41181 -1;41353 -1;41244 -1;41393 -1;41970 -1;42031 -1;42118 -1;42221 -1;42387 -1;42452 -1;42498 -1;42555 -1;42663 -1;42783 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10713 B12672.0;28176 B12672.61;28827 B12672.62;32754 B12672.17;33001 B12672.18;29360 B12672.41;30131 B12672.42;33955 B12672.19;34266 B12672.20;37106 B12672.66;37424 B12672.75;39318 B12672.21;39669 B12672.22;37605 B12672.43;37739 B12672.44;40068 B12672.23;40248 B12672.24;39143 B12672.59;41061 B12672.60;41181 B12672.25;41353 B12672.26;41244 B12672.45;41393 B12672.46;41970 B12672.27;42031 B12672.28;42118 B12672.67;42221 B12672.56;42387 B12672.29;42452 B12672.30;42498 B12672.47;42555 B12672.48;42663 B12672.31;42783 B12672.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10719 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1326847) 67108864, degreeTerms% "10719 1;10725 -1;18790 -1;20549 -1;20591 -1;21350 -1;27373 -1;29488 -1;29559 -1;31987 -1;28648 -1;30063 -1;32951 -1;34189 -1;37391 -1;37695 -1;39599 -1;40199 -1;28831 -1;33005 -1;30135 -1;34271 -1;37429 -1;39675 -1;37742 -1;40252 -1;41060 -1;41352 -1;41392 -1;42030 -1;42222 -1;42453 -1;42558 -1;42784 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10725 B12672.0;18790 B12672.63;20549 B12672.2;20591 B12672.34;21350 B12672.4;27373 B12672.50;29488 B12672.6;29559 B12672.36;31987 B12672.8;28648 B12672.58;30063 B12672.77;32951 B12672.38;34189 B12672.12;37391 B12672.52;37695 B12672.79;39599 B12672.40;40199 B12672.16;28831 B12672.62;33005 B12672.18;30135 B12672.42;34271 B12672.20;37429 B12672.54;39675 B12672.22;37742 B12672.44;40252 B12672.24;41060 B12672.60;41352 B12672.26;41392 B12672.46;42030 B12672.28;42222 B12672.56;42453 B12672.30;42558 B12672.48;42784 B12672.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10719 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-24045) 2097152, degreeTerms% "10719 1;10724 -1;19197 -1;20549 -1;21161 -1;21350 -1;27933 -1;29488 -1;31844 -1;31987 -1;28025 -1;30063 -1;33508 -1;34189 -1;35821 -1;37695 -1;40002 -1;40199 -1;32759 -1;33005 -1;33962 -1;34271 -1;39324 -1;39675 -1;40074 -1;40252 -1;41180 -1;41352 -1;41969 -1;42030 -1;42388 -1;42453 -1;42664 -1;42784 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10724 B12672.0;19197 B12672.1;20549 B12672.2;21161 B12672.3;21350 B12672.4;27933 B12672.5;29488 B12672.6;31844 B12672.7;31987 B12672.8;28025 B12672.9;30063 B12672.77;33508 B12672.11;34189 B12672.12;35821 B12672.13;37695 B12672.79;40002 B12672.15;40199 B12672.16;32759 B12672.17;33005 B12672.18;33962 B12672.19;34271 B12672.20;39324 B12672.21;39675 B12672.22;40074 B12672.23;40252 B12672.24;41180 B12672.25;41352 B12672.26;41969 B12672.27;42030 B12672.28;42388 B12672.29;42453 B12672.30;42664 B12672.31;42784 B12672.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10719 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1315083) 67108864, degreeTerms% "10719 1;10723 -1;19624 -1;20591 -1;21161 -1;21350 -1;29030 -1;29559 -1;31844 -1;31987 -1;32698 -1;32951 -1;33508 -1;34189 -1;39261 -1;39599 -1;40002 -1;40199 -1;29377 -1;30135 -1;33962 -1;34271 -1;37632 -1;37742 -1;40074 -1;40252 -1;41243 -1;41392 -1;41969 -1;42030 -1;42501 -1;42558 -1;42664 -1;42784 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10723 B12672.0;19624 B12672.33;20591 B12672.34;21161 B12672.3;21350 B12672.4;29030 B12672.35;29559 B12672.36;31844 B12672.7;31987 B12672.8;32698 B12672.37;32951 B12672.38;33508 B12672.11;34189 B12672.12;39261 B12672.39;39599 B12672.40;40002 B12672.15;40199 B12672.16;29377 B12672.41;30135 B12672.42;33962 B12672.19;34271 B12672.20;37632 B12672.43;37742 B12672.44;40074 B12672.23;40252 B12672.24;41243 B12672.45;41392 B12672.46;41969 B12672.27;42030 B12672.28;42501 B12672.47;42558 B12672.48;42664 B12672.31;42784 B12672.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10719 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1283253) 67108864, degreeTerms% "10719 1;10722 -1;25837 -1;27373 -1;27933 -1;29488 -1;29030 -1;29559 -1;31844 -1;31987 -1;33206 -1;37391 -1;35821 -1;37695 -1;39261 -1;39599 -1;40002 -1;40199 -1;37125 -1;37429 -1;39324 -1;39675 -1;37632 -1;37742 -1;40074 -1;40252 -1;42126 -1;42222 -1;42388 -1;42453 -1;42501 -1;42558 -1;42664 -1;42784 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10722 B12672.0;25837 B12672.49;27373 B12672.50;27933 B12672.5;29488 B12672.6;29030 B12672.35;29559 B12672.36;31844 B12672.7;31987 B12672.8;33206 B12672.51;37391 B12672.52;35821 B12672.13;37695 B12672.79;39261 B12672.39;39599 B12672.40;40002 B12672.15;40199 B12672.16;37125 B12672.53;37429 B12672.54;39324 B12672.21;39675 B12672.22;37632 B12672.43;37742 B12672.44;40074 B12672.23;40252 B12672.24;42126 B12672.67;42222 B12672.56;42388 B12672.29;42453 B12672.30;42501 B12672.47;42558 B12672.48;42664 B12672.31;42784 B12672.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10719 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-442133) 67108864, degreeTerms% "10719 1;10721 -1;26607 -1;28648 -1;28025 -1;30063 -1;32698 -1;32951 -1;33508 -1;34189 -1;33206 -1;37391 -1;35821 -1;37695 -1;39261 -1;39599 -1;40002 -1;40199 -1;39134 -1;41060 -1;41180 -1;41352 -1;41243 -1;41392 -1;41969 -1;42030 -1;42126 -1;42222 -1;42388 -1;42453 -1;42501 -1;42558 -1;42664 -1;42784 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10721 B12672.0;26607 B12672.57;28648 B12672.58;28025 B12672.9;30063 B12672.77;32698 B12672.37;32951 B12672.38;33508 B12672.11;34189 B12672.12;33206 B12672.51;37391 B12672.52;35821 B12672.13;37695 B12672.79;39261 B12672.39;39599 B12672.40;40002 B12672.15;40199 B12672.16;39134 B12672.59;41060 B12672.60;41180 B12672.25;41352 B12672.26;41243 B12672.45;41392 B12672.46;41969 B12672.27;42030 B12672.28;42126 B12672.67;42222 B12672.56;42388 B12672.29;42453 B12672.30;42501 B12672.47;42558 B12672.48;42664 B12672.31;42784 B12672.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10719 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1994265) 67108864, degreeTerms% "10719 1;10720 -1;28180 -1;28831 -1;32759 -1;33005 -1;29377 -1;30135 -1;33962 -1;34271 -1;37125 -1;37429 -1;39324 -1;39675 -1;37632 -1;37742 -1;40074 -1;40252 -1;39134 -1;41060 -1;41180 -1;41352 -1;41243 -1;41392 -1;41969 -1;42030 -1;42126 -1;42222 -1;42388 -1;42453 -1;42501 -1;42558 -1;42664 -1;42784 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10720 B12672.0;28180 B12672.61;28831 B12672.62;32759 B12672.17;33005 B12672.18;29377 B12672.41;30135 B12672.42;33962 B12672.19;34271 B12672.20;37125 B12672.53;37429 B12672.54;39324 B12672.21;39675 B12672.22;37632 B12672.43;37742 B12672.44;40074 B12672.23;40252 B12672.24;39134 B12672.59;41060 B12672.60;41180 B12672.25;41352 B12672.26;41243 B12672.45;41392 B12672.46;41969 B12672.27;42030 B12672.28;42126 B12672.67;42222 B12672.56;42388 B12672.29;42453 B12672.30;42501 B12672.47;42558 B12672.48;42664 B12672.31;42784 B12672.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10726 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-389249) 16777216, degreeTerms% "10726 1;10732 -1;18791 -1;20598 -1;20608 -1;21351 -1;27374 -1;29569 -1;29582 -1;31990 -1;28841 -1;30145 -1;33016 -1;34286 -1;37440 -1;37751 -1;39696 -1;40265 -1;28864 -1;33027 -1;30158 -1;34300 -1;37449 -1;39710 -1;37761 -1;40276 -1;41070 -1;41404 -1;41412 -1;42032 -1;42283 -1;42680 -1;42694 -1;42832 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10732 B12672.80;18791 B12672.81;20598 B12672.82;20608 B12672.83;21351 B12672.84;27374 B12672.85;29569 B12672.86;29582 B12672.87;31990 B12672.88;28841 B12672.89;30145 B12672.90;33016 B12672.91;34286 B12672.92;37440 B12672.93;37751 B12672.94;39696 B12672.95;40265 B12672.96;28864 B12672.97;33027 B12672.98;30158 B12672.99;34300 B12672.100;37449 B12672.101;39710 B12672.102;37761 B12672.103;40276 B12672.104;41070 B12672.105;41404 B12672.106;41412 B12672.107;42032 B12672.108;42283 B12672.109;42680 B12672.110;42694 B12672.111;42832 B12672.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10726 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1041485) 67108864, degreeTerms% "10726 1;10731 -1;19660 -1;20598 -1;21258 -1;21351 -1;29039 -1;29569 -1;31847 -1;31990 -1;29413 -1;30145 -1;33975 -1;34286 -1;37645 -1;37751 -1;40095 -1;40265 -1;32786 -1;33027 -1;33983 -1;34300 -1;39358 -1;39710 -1;40109 -1;40276 -1;41264 -1;41404 -1;41975 -1;42032 -1;42560 -1;42680 -1;42785 -1;42832 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10731 B12672.80;19660 B12672.113;20598 B12672.82;21258 B12672.114;21351 B12672.84;29039 B12672.115;29569 B12672.86;31847 B12672.116;31990 B12672.88;29413 B12672.117;30145 B12672.90;33975 B12672.118;34286 B12672.92;37645 B12672.119;37751 B12672.94;40095 B12672.120;40265 B12672.96;32786 B12672.121;33027 B12672.98;33983 B12672.122;34300 B12672.100;39358 B12672.123;39710 B12672.102;40109 B12672.124;40276 B12672.104;41264 B12672.125;41404 B12672.106;41975 B12672.126;42032 B12672.108;42560 B12672.127;42680 B12672.110;42785 B12672.128;42832 B12672.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10726 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-150037) 8388608, degreeTerms% "10726 1;10730 -1;19705 -1;20608 -1;21258 -1;21351 -1;29046 -1;29582 -1;31847 -1;31990 -1;32774 -1;33016 -1;33975 -1;34286 -1;39345 -1;39696 -1;40095 -1;40265 -1;29470 -1;30158 -1;33983 -1;34300 -1;37653 -1;37761 -1;40109 -1;40276 -1;41277 -1;41412 -1;41975 -1;42032 -1;42574 -1;42694 -1;42785 -1;42832 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10730 B12672.80;19705 B12672.129;20608 B12672.83;21258 B12672.114;21351 B12672.84;29046 B12672.130;29582 B12672.87;31847 B12672.116;31990 B12672.88;32774 B12672.131;33016 B12672.91;33975 B12672.118;34286 B12672.92;39345 B12672.132;39696 B12672.95;40095 B12672.120;40265 B12672.96;29470 B12672.133;30158 B12672.99;33983 B12672.122;34300 B12672.100;37653 B12672.134;37761 B12672.103;40109 B12672.124;40276 B12672.104;41277 B12672.135;41412 B12672.107;41975 B12672.126;42032 B12672.108;42574 B12672.136;42694 B12672.111;42785 B12672.128;42832 B12672.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10726 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-322723) 16777216, degreeTerms% "10726 1;10729 -1;26481 -1;27374 -1;29039 -1;29569 -1;29046 -1;29582 -1;31847 -1;31990 -1;37127 -1;37440 -1;37645 -1;37751 -1;39345 -1;39696 -1;40095 -1;40265 -1;37160 -1;37449 -1;39358 -1;39710 -1;37653 -1;37761 -1;40109 -1;40276 -1;42223 -1;42283 -1;42560 -1;42680 -1;42574 -1;42694 -1;42785 -1;42832 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10729 B12672.80;26481 B12672.137;27374 B12672.85;29039 B12672.115;29569 B12672.86;29046 B12672.130;29582 B12672.87;31847 B12672.116;31990 B12672.88;37127 B12672.138;37440 B12672.93;37645 B12672.119;37751 B12672.94;39345 B12672.132;39696 B12672.95;40095 B12672.120;40265 B12672.96;37160 B12672.139;37449 B12672.101;39358 B12672.123;39710 B12672.102;37653 B12672.134;37761 B12672.103;40109 B12672.124;40276 B12672.104;42223 B12672.140;42283 B12672.109;42560 B12672.127;42680 B12672.110;42574 B12672.136;42694 B12672.111;42785 B12672.128;42832 B12672.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10726 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-667523) 33554432, degreeTerms% "10726 1;10728 -1;28190 -1;28841 -1;29413 -1;30145 -1;32774 -1;33016 -1;33975 -1;34286 -1;37127 -1;37440 -1;37645 -1;37751 -1;39345 -1;39696 -1;40095 -1;40265 -1;40911 -1;41070 -1;41264 -1;41404 -1;41277 -1;41412 -1;41975 -1;42032 -1;42223 -1;42283 -1;42560 -1;42680 -1;42574 -1;42694 -1;42785 -1;42832 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10728 B12672.80;28190 B12672.141;28841 B12672.89;29413 B12672.117;30145 B12672.90;32774 B12672.131;33016 B12672.91;33975 B12672.118;34286 B12672.92;37127 B12672.138;37440 B12672.93;37645 B12672.119;37751 B12672.94;39345 B12672.132;39696 B12672.95;40095 B12672.120;40265 B12672.96;40911 B12672.142;41070 B12672.105;41264 B12672.125;41404 B12672.106;41277 B12672.135;41412 B12672.107;41975 B12672.126;42032 B12672.108;42223 B12672.140;42283 B12672.109;42560 B12672.127;42680 B12672.110;42574 B12672.136;42694 B12672.111;42785 B12672.128;42832 B12672.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10726 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-247087) 16777216, degreeTerms% "10726 1;10727 -1;28211 -1;28864 -1;32786 -1;33027 -1;29470 -1;30158 -1;33983 -1;34300 -1;37160 -1;37449 -1;39358 -1;39710 -1;37653 -1;37761 -1;40109 -1;40276 -1;40911 -1;41070 -1;41264 -1;41404 -1;41277 -1;41412 -1;41975 -1;42032 -1;42223 -1;42283 -1;42560 -1;42680 -1;42574 -1;42694 -1;42785 -1;42832 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10727 B12672.80;28211 B12672.143;28864 B12672.97;32786 B12672.121;33027 B12672.98;29470 B12672.133;30158 B12672.99;33983 B12672.122;34300 B12672.100;37160 B12672.139;37449 B12672.101;39358 B12672.123;39710 B12672.102;37653 B12672.134;37761 B12672.103;40109 B12672.124;40276 B12672.104;40911 B12672.142;41070 B12672.105;41264 B12672.125;41404 B12672.106;41277 B12672.135;41412 B12672.107;41975 B12672.126;42032 B12672.108;42223 B12672.140;42283 B12672.109;42560 B12672.127;42680 B12672.110;42574 B12672.136;42694 B12672.111;42785 B12672.128;42832 B12672.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10733 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-217075) 33554432, degreeTerms% "10733 1;10737 -1;18792 -1;20599 -2;21352 -1;27375 -1;29570 -2;31991 -1;28843 -2;30146 -2;33017 -2;34287 -2;37441 -2;37752 -2;39697 -2;40266 -2;41071 -1;41405 -2;42033 -1;42284 -1;42681 -2;42833 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10737 B12672.144;18792 B12672.81;20599 B12672.82;20599 B12672.83;21352 B12672.84;27375 B12672.85;29570 B12672.86;29570 B12672.87;31991 B12672.88;28843 B12672.89;30146 B12672.90;33017 B12672.91;34287 B12672.92;37441 B12672.93;37752 B12672.94;39697 B12672.95;40266 B12672.96;28843 B12672.97;33017 B12672.98;30146 B12672.99;34287 B12672.100;37441 B12672.101;39697 B12672.102;37752 B12672.103;40266 B12672.104;41071 B12672.105;41405 B12672.106;41405 B12672.107;42033 B12672.108;42284 B12672.109;42681 B12672.110;42681 B12672.111;42833 B12672.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12752
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12768

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10733 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-15769) 4194304, degreeTerms% "10733 1;10736 -1;19665 -1;20599 -1;21259 -1;21352 -1;29040 -1;29570 -1;31848 -1;31991 -1;29419 -1;30146 -1;33976 -2;34287 -2;37646 -1;37752 -1;40096 -2;40266 -2;32775 -1;33017 -1;39346 -1;39697 -1;41265 -1;41405 -1;41976 -1;42033 -1;42561 -1;42681 -1;42786 -1;42833 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10736 B12672.144;19665 B12672.113;20599 B12672.82;21259 B12672.114;21352 B12672.84;29040 B12672.115;29570 B12672.86;31848 B12672.116;31991 B12672.88;29419 B12672.117;30146 B12672.90;33976 B12672.118;34287 B12672.92;37646 B12672.119;37752 B12672.94;40096 B12672.120;40266 B12672.96;32775 B12672.121;33017 B12672.98;33976 B12672.122;34287 B12672.100;39346 B12672.123;39697 B12672.102;40096 B12672.124;40266 B12672.104;41265 B12672.125;41405 B12672.106;41976 B12672.126;42033 B12672.108;42561 B12672.127;42681 B12672.110;42786 B12672.128;42833 B12672.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10733 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-15769) 4194304, degreeTerms% "10733 1;10736 -1;19665 -1;20599 -1;21259 -1;21352 -1;29040 -1;29570 -1;31848 -1;31991 -1;32775 -1;33017 -1;33976 -2;34287 -2;39346 -1;39697 -1;40096 -2;40266 -2;29419 -1;30146 -1;37646 -1;37752 -1;41265 -1;41405 -1;41976 -1;42033 -1;42561 -1;42681 -1;42786 -1;42833 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10736 B12672.144;19665 B12672.113;20599 B12672.82;21259 B12672.114;21352 B12672.84;29040 B12672.115;29570 B12672.86;31848 B12672.116;31991 B12672.88;29419 B12672.117;30146 B12672.90;33976 B12672.118;34287 B12672.92;37646 B12672.119;37752 B12672.94;40096 B12672.120;40266 B12672.96;32775 B12672.121;33017 B12672.98;33976 B12672.122;34287 B12672.100;39346 B12672.123;39697 B12672.102;40096 B12672.124;40266 B12672.104;41265 B12672.125;41405 B12672.106;41976 B12672.126;42033 B12672.108;42561 B12672.127;42681 B12672.110;42786 B12672.128;42833 B12672.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10733 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-201601) 33554432, degreeTerms% "10733 1;10735 -1;26482 -1;27375 -1;29040 -2;29570 -2;31848 -1;31991 -1;37130 -2;37441 -2;37646 -2;37752 -2;39346 -2;39697 -2;40096 -2;40266 -2;42224 -1;42284 -1;42561 -2;42681 -2;42786 -1;42833 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10735 B12672.144;26482 B12672.137;27375 B12672.85;29040 B12672.115;29570 B12672.86;29040 B12672.130;29570 B12672.87;31848 B12672.116;31991 B12672.88;37130 B12672.138;37441 B12672.93;37646 B12672.119;37752 B12672.94;39346 B12672.132;39697 B12672.95;40096 B12672.120;40266 B12672.96;37130 B12672.139;37441 B12672.101;39346 B12672.123;39697 B12672.102;37646 B12672.134;37752 B12672.103;40096 B12672.124;40266 B12672.104;42224 B12672.140;42284 B12672.109;42561 B12672.127;42681 B12672.110;42561 B12672.136;42681 B12672.111;42786 B12672.128;42833 B12672.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10733 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-467079) 67108864, degreeTerms% "10733 1;10734 -1;28192 -1;28843 -1;29419 -1;30146 -1;32775 -1;33017 -1;33976 -1;34287 -1;37130 -1;37441 -1;37646 -1;37752 -1;39346 -1;39697 -1;40096 -1;40266 -1;40912 -1;41071 -1;41265 -2;41405 -2;41976 -1;42033 -1;42224 -1;42284 -1;42561 -2;42681 -2;42786 -1;42833 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10734 B12672.144;28192 B12672.141;28843 B12672.89;29419 B12672.117;30146 B12672.90;32775 B12672.131;33017 B12672.91;33976 B12672.118;34287 B12672.92;37130 B12672.138;37441 B12672.93;37646 B12672.119;37752 B12672.94;39346 B12672.132;39697 B12672.95;40096 B12672.120;40266 B12672.96;40912 B12672.142;41071 B12672.105;41265 B12672.125;41405 B12672.106;41265 B12672.135;41405 B12672.107;41976 B12672.126;42033 B12672.108;42224 B12672.140;42284 B12672.109;42561 B12672.127;42681 B12672.110;42561 B12672.136;42681 B12672.111;42786 B12672.128;42833 B12672.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10733 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-467079) 67108864, degreeTerms% "10733 1;10734 -1;28192 -1;28843 -1;32775 -1;33017 -1;29419 -1;30146 -1;33976 -1;34287 -1;37130 -1;37441 -1;39346 -1;39697 -1;37646 -1;37752 -1;40096 -1;40266 -1;40912 -1;41071 -1;41265 -2;41405 -2;41976 -1;42033 -1;42224 -1;42284 -1;42561 -2;42681 -2;42786 -1;42833 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10734 B12672.144;28192 B12672.141;28843 B12672.89;29419 B12672.117;30146 B12672.90;32775 B12672.131;33017 B12672.91;33976 B12672.118;34287 B12672.92;37130 B12672.138;37441 B12672.93;37646 B12672.119;37752 B12672.94;39346 B12672.132;39697 B12672.95;40096 B12672.120;40266 B12672.96;40912 B12672.142;41071 B12672.105;41265 B12672.125;41405 B12672.106;41265 B12672.135;41405 B12672.107;41976 B12672.126;42033 B12672.108;42224 B12672.140;42284 B12672.109;42561 B12672.127;42681 B12672.110;42561 B12672.136;42681 B12672.111;42786 B12672.128;42833 B12672.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10738 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-644711) 33554432, degreeTerms% "10738 1;10744 -1;18793 -1;20600 -1;20609 -1;21353 -1;27375 -1;29571 -1;29583 -1;31992 -1;28844 -1;30149 -1;33019 -1;34290 -1;37441 -1;37753 -1;39699 -1;40267 -1;28865 -1;33029 -1;30161 -1;34303 -1;37451 -1;39712 -1;37763 -1;40278 -1;41075 -1;41407 -1;41416 -1;42035 -1;42285 -1;42682 -1;42695 -1;42834 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10744 B12672.80;18793 B12672.81;20600 B12672.82;20609 B12672.83;21353 B12672.84;27375 B12672.145;29571 B12672.86;29583 B12672.87;31992 B12672.88;28844 B12672.89;30149 B12672.90;33019 B12672.91;34290 B12672.92;37441 B12672.146;37753 B12672.94;39699 B12672.95;40267 B12672.96;28865 B12672.97;33029 B12672.98;30161 B12672.99;34303 B12672.100;37451 B12672.101;39712 B12672.102;37763 B12672.103;40278 B12672.104;41075 B12672.105;41407 B12672.147;41416 B12672.107;42035 B12672.148;42285 B12672.109;42682 B12672.110;42695 B12672.111;42834 B12672.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10738 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-916081) 67108864, degreeTerms% "10738 1;10743 -1;19666 -1;20600 -1;21260 -1;21353 -1;29041 -1;29571 -1;31849 -1;31992 -1;29420 -1;30149 -1;33978 -1;34290 -1;37647 -1;37753 -1;40097 -1;40267 -1;32788 -1;33029 -1;33985 -1;34303 -1;39359 -1;39712 -1;40110 -1;40278 -1;41268 -1;41407 -1;41979 -1;42035 -1;42562 -1;42682 -1;42787 -1;42834 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10743 B12672.80;19666 B12672.113;20600 B12672.82;21260 B12672.114;21353 B12672.84;29041 B12672.115;29571 B12672.86;31849 B12672.116;31992 B12672.88;29420 B12672.117;30149 B12672.90;33978 B12672.118;34290 B12672.92;37647 B12672.119;37753 B12672.94;40097 B12672.120;40267 B12672.96;32788 B12672.121;33029 B12672.98;33985 B12672.122;34303 B12672.100;39359 B12672.123;39712 B12672.102;40110 B12672.124;40278 B12672.104;41268 B12672.125;41407 B12672.147;41979 B12672.126;42035 B12672.148;42562 B12672.127;42682 B12672.110;42787 B12672.128;42834 B12672.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10738 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-194093) 8388608, degreeTerms% "10738 1;10742 -1;19706 -1;20609 -1;21260 -1;21353 -1;29047 -1;29583 -1;31849 -1;31992 -1;32777 -1;33019 -1;33978 -1;34290 -1;39347 -1;39699 -1;40097 -1;40267 -1;29471 -1;30161 -1;33985 -1;34303 -1;37654 -1;37763 -1;40110 -1;40278 -1;41280 -1;41416 -1;41979 -1;42035 -1;42575 -1;42695 -1;42787 -1;42834 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10742 B12672.80;19706 B12672.129;20609 B12672.83;21260 B12672.114;21353 B12672.84;29047 B12672.130;29583 B12672.87;31849 B12672.116;31992 B12672.88;32777 B12672.131;33019 B12672.91;33978 B12672.118;34290 B12672.92;39347 B12672.132;39699 B12672.95;40097 B12672.120;40267 B12672.96;29471 B12672.133;30161 B12672.99;33985 B12672.122;34303 B12672.100;37654 B12672.134;37763 B12672.103;40110 B12672.124;40278 B12672.104;41280 B12672.135;41416 B12672.107;41979 B12672.126;42035 B12672.148;42575 B12672.136;42695 B12672.111;42787 B12672.128;42834 B12672.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10738 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-560041) 33554432, degreeTerms% "10738 1;10741 -1;26462 -1;27375 -1;29041 -1;29571 -1;29047 -1;29583 -1;31849 -1;31992 -1;37128 -1;37441 -1;37647 -1;37753 -1;39347 -1;39699 -1;40097 -1;40267 -1;37141 -1;37451 -1;39359 -1;39712 -1;37654 -1;37763 -1;40110 -1;40278 -1;42225 -1;42285 -1;42562 -1;42682 -1;42575 -1;42695 -1;42787 -1;42834 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10741 B12672.80;26462 B12672.137;27375 B12672.145;29041 B12672.115;29571 B12672.86;29047 B12672.130;29583 B12672.87;31849 B12672.116;31992 B12672.88;37128 B12672.138;37441 B12672.146;37647 B12672.119;37753 B12672.94;39347 B12672.132;39699 B12672.95;40097 B12672.120;40267 B12672.96;37141 B12672.139;37451 B12672.101;39359 B12672.123;39712 B12672.102;37654 B12672.134;37763 B12672.103;40110 B12672.124;40278 B12672.104;42225 B12672.140;42285 B12672.109;42562 B12672.127;42682 B12672.110;42575 B12672.136;42695 B12672.111;42787 B12672.128;42834 B12672.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10738 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1838443) 67108864, degreeTerms% "10738 1;10740 -1;28193 -1;28844 -1;29420 -1;30149 -1;32777 -1;33019 -1;33978 -1;34290 -1;37128 -1;37441 -1;37647 -1;37753 -1;39347 -1;39699 -1;40097 -1;40267 -1;40915 -1;41075 -1;41268 -1;41407 -1;41280 -1;41416 -1;41979 -1;42035 -1;42225 -1;42285 -1;42562 -1;42682 -1;42575 -1;42695 -1;42787 -1;42834 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10740 B12672.80;28193 B12672.141;28844 B12672.89;29420 B12672.117;30149 B12672.90;32777 B12672.131;33019 B12672.91;33978 B12672.118;34290 B12672.92;37128 B12672.138;37441 B12672.146;37647 B12672.119;37753 B12672.94;39347 B12672.132;39699 B12672.95;40097 B12672.120;40267 B12672.96;40915 B12672.142;41075 B12672.105;41268 B12672.125;41407 B12672.147;41280 B12672.135;41416 B12672.107;41979 B12672.126;42035 B12672.148;42225 B12672.140;42285 B12672.109;42562 B12672.127;42682 B12672.110;42575 B12672.136;42695 B12672.111;42787 B12672.128;42834 B12672.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10738 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-454513) 33554432, degreeTerms% "10738 1;10739 -1;28212 -1;28865 -1;32788 -1;33029 -1;29471 -1;30161 -1;33985 -1;34303 -1;37141 -1;37451 -1;39359 -1;39712 -1;37654 -1;37763 -1;40110 -1;40278 -1;40915 -1;41075 -1;41268 -1;41407 -1;41280 -1;41416 -1;41979 -1;42035 -1;42225 -1;42285 -1;42562 -1;42682 -1;42575 -1;42695 -1;42787 -1;42834 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10739 B12672.80;28212 B12672.143;28865 B12672.97;32788 B12672.121;33029 B12672.98;29471 B12672.133;30161 B12672.99;33985 B12672.122;34303 B12672.100;37141 B12672.139;37451 B12672.101;39359 B12672.123;39712 B12672.102;37654 B12672.134;37763 B12672.103;40110 B12672.124;40278 B12672.104;40915 B12672.142;41075 B12672.105;41268 B12672.125;41407 B12672.147;41280 B12672.135;41416 B12672.107;41979 B12672.126;42035 B12672.148;42225 B12672.140;42285 B12672.109;42562 B12672.127;42682 B12672.110;42575 B12672.136;42695 B12672.111;42787 B12672.128;42834 B12672.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10745 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1794361) 67108864, degreeTerms% "10745 1;10751 -1;18794 -1;20601 -1;20611 -1;21354 -1;27376 -1;29573 -1;29586 -1;31993 -1;28842 -1;30147 -1;33018 -1;34289 -1;37442 -1;37754 -1;39700 -1;40268 -1;28867 -1;33030 -1;30162 -1;34304 -1;37453 -1;39714 -1;37765 -1;40280 -1;41073 -1;41406 -1;41415 -1;42034 -1;42286 -1;42683 -1;42697 -1;42835 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10751 B12672.80;18794 B12672.81;20601 B12672.82;20611 B12672.83;21354 B12672.84;27376 B12672.145;29573 B12672.86;29586 B12672.87;31993 B12672.88;28842 B12672.89;30147 B12672.90;33018 B12672.91;34289 B12672.92;37442 B12672.146;37754 B12672.94;39700 B12672.95;40268 B12672.96;28867 B12672.97;33030 B12672.98;30162 B12672.99;34304 B12672.100;37453 B12672.101;39714 B12672.102;37765 B12672.103;40280 B12672.104;41073 B12672.105;41406 B12672.106;41415 B12672.107;42034 B12672.108;42286 B12672.109;42683 B12672.110;42697 B12672.111;42835 B12672.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10745 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1534687) 67108864, degreeTerms% "10745 1;10750 -1;19667 -1;20601 -1;21261 -1;21354 -1;29042 -1;29573 -1;31850 -1;31993 -1;29418 -1;30147 -1;33977 -1;34289 -1;37648 -1;37754 -1;40098 -1;40268 -1;32789 -1;33030 -1;33986 -1;34304 -1;39361 -1;39714 -1;40112 -1;40280 -1;41266 -1;41406 -1;41977 -1;42034 -1;42563 -1;42683 -1;42788 -1;42835 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10750 B12672.80;19667 B12672.113;20601 B12672.82;21261 B12672.114;21354 B12672.84;29042 B12672.115;29573 B12672.86;31850 B12672.116;31993 B12672.88;29418 B12672.117;30147 B12672.90;33977 B12672.118;34289 B12672.92;37648 B12672.119;37754 B12672.94;40098 B12672.120;40268 B12672.96;32789 B12672.121;33030 B12672.98;33986 B12672.122;34304 B12672.100;39361 B12672.123;39714 B12672.102;40112 B12672.124;40280 B12672.104;41266 B12672.125;41406 B12672.106;41977 B12672.126;42034 B12672.108;42563 B12672.127;42683 B12672.110;42788 B12672.128;42835 B12672.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10745 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-854673) 33554432, degreeTerms% "10745 1;10749 -1;19708 -1;20611 -1;21261 -1;21354 -1;29049 -1;29586 -1;31850 -1;31993 -1;32776 -1;33018 -1;33977 -1;34289 -1;39348 -1;39700 -1;40098 -1;40268 -1;29472 -1;30162 -1;33986 -1;34304 -1;37656 -1;37765 -1;40112 -1;40280 -1;41279 -1;41415 -1;41977 -1;42034 -1;42577 -1;42697 -1;42788 -1;42835 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10749 B12672.80;19708 B12672.129;20611 B12672.83;21261 B12672.114;21354 B12672.84;29049 B12672.130;29586 B12672.87;31850 B12672.116;31993 B12672.88;32776 B12672.131;33018 B12672.91;33977 B12672.118;34289 B12672.92;39348 B12672.132;39700 B12672.95;40098 B12672.120;40268 B12672.96;29472 B12672.133;30162 B12672.99;33986 B12672.122;34304 B12672.100;37656 B12672.134;37765 B12672.103;40112 B12672.124;40280 B12672.104;41279 B12672.135;41415 B12672.107;41977 B12672.126;42034 B12672.108;42577 B12672.136;42697 B12672.111;42788 B12672.128;42835 B12672.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10745 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1519611) 67108864, degreeTerms% "10745 1;10748 -1;26483 -1;27376 -1;29042 -1;29573 -1;29049 -1;29586 -1;31850 -1;31993 -1;37129 -1;37442 -1;37648 -1;37754 -1;39348 -1;39700 -1;40098 -1;40268 -1;37161 -1;37453 -1;39361 -1;39714 -1;37656 -1;37765 -1;40112 -1;40280 -1;42226 -1;42286 -1;42563 -1;42683 -1;42577 -1;42697 -1;42788 -1;42835 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10748 B12672.80;26483 B12672.137;27376 B12672.145;29042 B12672.115;29573 B12672.86;29049 B12672.130;29586 B12672.87;31850 B12672.116;31993 B12672.88;37129 B12672.138;37442 B12672.146;37648 B12672.119;37754 B12672.94;39348 B12672.132;39700 B12672.95;40098 B12672.120;40268 B12672.96;37161 B12672.139;37453 B12672.101;39361 B12672.123;39714 B12672.102;37656 B12672.134;37765 B12672.103;40112 B12672.124;40280 B12672.104;42226 B12672.140;42286 B12672.109;42563 B12672.127;42683 B12672.110;42577 B12672.136;42697 B12672.111;42788 B12672.128;42835 B12672.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10745 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-755585) 67108864, degreeTerms% "10745 1;10747 -1;28191 -1;28842 -1;29418 -1;30147 -1;32776 -1;33018 -1;33977 -1;34289 -1;37129 -1;37442 -1;37648 -1;37754 -1;39348 -1;39700 -1;40098 -1;40268 -1;40913 -1;41073 -1;41266 -1;41406 -1;41279 -1;41415 -1;41977 -1;42034 -1;42226 -1;42286 -1;42563 -1;42683 -1;42577 -1;42697 -1;42788 -1;42835 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10747 B12672.80;28191 B12672.141;28842 B12672.89;29418 B12672.117;30147 B12672.90;32776 B12672.131;33018 B12672.91;33977 B12672.118;34289 B12672.92;37129 B12672.138;37442 B12672.146;37648 B12672.119;37754 B12672.94;39348 B12672.132;39700 B12672.95;40098 B12672.120;40268 B12672.96;40913 B12672.142;41073 B12672.105;41266 B12672.125;41406 B12672.106;41279 B12672.135;41415 B12672.107;41977 B12672.126;42034 B12672.108;42226 B12672.140;42286 B12672.109;42563 B12672.127;42683 B12672.110;42577 B12672.136;42697 B12672.111;42788 B12672.128;42835 B12672.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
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

end EN.Certificate.ReplayDegreeRows.Rows12768
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12784

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10745 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1196883) 67108864, degreeTerms% "10745 1;10746 -1;28213 -1;28867 -1;32789 -1;33030 -1;29472 -1;30162 -1;33986 -1;34304 -1;37161 -1;37453 -1;39361 -1;39714 -1;37656 -1;37765 -1;40112 -1;40280 -1;40913 -1;41073 -1;41266 -1;41406 -1;41279 -1;41415 -1;41977 -1;42034 -1;42226 -1;42286 -1;42563 -1;42683 -1;42577 -1;42697 -1;42788 -1;42835 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10746 B12672.80;28213 B12672.143;28867 B12672.97;32789 B12672.121;33030 B12672.98;29472 B12672.133;30162 B12672.99;33986 B12672.122;34304 B12672.100;37161 B12672.139;37453 B12672.101;39361 B12672.123;39714 B12672.102;37656 B12672.134;37765 B12672.103;40112 B12672.124;40280 B12672.104;40913 B12672.142;41073 B12672.105;41266 B12672.125;41406 B12672.106;41279 B12672.135;41415 B12672.107;41977 B12672.126;42034 B12672.108;42226 B12672.140;42286 B12672.109;42563 B12672.127;42683 B12672.110;42577 B12672.136;42697 B12672.111;42788 B12672.128;42835 B12672.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10752 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-265671) 33554432, degreeTerms% "10752 1;10758 -1;18795 -1;20602 -1;20610 -1;21355 -1;27377 -1;29574 -1;29585 -1;31994 -1;28846 -1;30150 -1;33020 -1;34291 -1;37443 -1;37755 -1;39701 -1;40269 -1;28854 -1;33028 -1;30159 -1;34302 -1;37452 -1;39713 -1;37764 -1;40279 -1;41074 -1;41407 -1;41414 -1;42035 -1;42287 -1;42684 -1;42696 -1;42836 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10758 B12672.80;18795 B12672.81;20602 B12672.82;20610 B12672.83;21355 B12672.84;27377 B12672.85;29574 B12672.86;29585 B12672.87;31994 B12672.88;28846 B12672.89;30150 B12672.90;33020 B12672.91;34291 B12672.92;37443 B12672.93;37755 B12672.94;39701 B12672.95;40269 B12672.96;28854 B12672.97;33028 B12672.98;30159 B12672.99;34302 B12672.100;37452 B12672.101;39713 B12672.102;37764 B12672.103;40279 B12672.104;41074 B12672.105;41407 B12672.106;41414 B12672.107;42035 B12672.108;42287 B12672.109;42684 B12672.110;42696 B12672.111;42836 B12672.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10752 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-360715) 33554432, degreeTerms% "10752 1;10757 -1;19668 -1;20602 -1;21262 -1;21355 -1;29043 -1;29574 -1;31851 -1;31994 -1;29421 -1;30150 -1;33979 -1;34291 -1;37649 -1;37755 -1;40099 -1;40269 -1;32787 -1;33028 -1;33984 -1;34302 -1;39360 -1;39713 -1;40111 -1;40279 -1;41267 -1;41407 -1;41978 -1;42035 -1;42564 -1;42684 -1;42789 -1;42836 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10757 B12672.80;19668 B12672.113;20602 B12672.82;21262 B12672.114;21355 B12672.84;29043 B12672.115;29574 B12672.86;31851 B12672.116;31994 B12672.88;29421 B12672.117;30150 B12672.90;33979 B12672.118;34291 B12672.92;37649 B12672.119;37755 B12672.94;40099 B12672.120;40269 B12672.96;32787 B12672.121;33028 B12672.98;33984 B12672.122;34302 B12672.100;39360 B12672.123;39713 B12672.102;40111 B12672.124;40279 B12672.104;41267 B12672.125;41407 B12672.106;41978 B12672.126;42035 B12672.108;42564 B12672.127;42684 B12672.110;42789 B12672.128;42836 B12672.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10752 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1315919) 67108864, degreeTerms% "10752 1;10756 -1;19707 -1;20610 -1;21262 -1;21355 -1;29048 -1;29585 -1;31851 -1;31994 -1;32778 -1;33020 -1;33979 -1;34291 -1;39349 -1;39701 -1;40099 -1;40269 -1;29464 -1;30159 -1;33984 -1;34302 -1;37655 -1;37764 -1;40111 -1;40279 -1;41278 -1;41414 -1;41978 -1;42035 -1;42576 -1;42696 -1;42789 -1;42836 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10756 B12672.80;19707 B12672.129;20610 B12672.83;21262 B12672.114;21355 B12672.84;29048 B12672.130;29585 B12672.87;31851 B12672.116;31994 B12672.88;32778 B12672.131;33020 B12672.91;33979 B12672.118;34291 B12672.92;39349 B12672.132;39701 B12672.95;40099 B12672.120;40269 B12672.96;29464 B12672.133;30159 B12672.99;33984 B12672.122;34302 B12672.100;37655 B12672.134;37764 B12672.103;40111 B12672.124;40279 B12672.104;41278 B12672.135;41414 B12672.107;41978 B12672.126;42035 B12672.108;42576 B12672.136;42696 B12672.111;42789 B12672.128;42836 B12672.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10752 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-662733) 67108864, degreeTerms% "10752 1;10755 -1;26484 -1;27377 -1;29043 -1;29574 -1;29048 -1;29585 -1;31851 -1;31994 -1;37131 -1;37443 -1;37649 -1;37755 -1;39349 -1;39701 -1;40099 -1;40269 -1;37151 -1;37452 -1;39360 -1;39713 -1;37655 -1;37764 -1;40111 -1;40279 -1;42227 -1;42287 -1;42564 -1;42684 -1;42576 -1;42696 -1;42789 -1;42836 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10755 B12672.80;26484 B12672.137;27377 B12672.85;29043 B12672.115;29574 B12672.86;29048 B12672.130;29585 B12672.87;31851 B12672.116;31994 B12672.88;37131 B12672.138;37443 B12672.93;37649 B12672.119;37755 B12672.94;39349 B12672.132;39701 B12672.95;40099 B12672.120;40269 B12672.96;37151 B12672.139;37452 B12672.101;39360 B12672.123;39713 B12672.102;37655 B12672.134;37764 B12672.103;40111 B12672.124;40279 B12672.104;42227 B12672.140;42287 B12672.109;42564 B12672.127;42684 B12672.110;42576 B12672.136;42696 B12672.111;42789 B12672.128;42836 B12672.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10752 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-64131) 8388608, degreeTerms% "10752 1;10754 -1;28194 -1;28846 -1;29421 -1;30150 -1;32778 -1;33020 -1;33979 -1;34291 -1;37131 -1;37443 -1;37649 -1;37755 -1;39349 -1;39701 -1;40099 -1;40269 -1;40914 -1;41074 -1;41267 -1;41407 -1;41278 -1;41414 -1;41978 -1;42035 -1;42227 -1;42287 -1;42564 -1;42684 -1;42576 -1;42696 -1;42789 -1;42836 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10754 B12672.80;28194 B12672.141;28846 B12672.89;29421 B12672.117;30150 B12672.90;32778 B12672.131;33020 B12672.91;33979 B12672.118;34291 B12672.92;37131 B12672.138;37443 B12672.93;37649 B12672.119;37755 B12672.94;39349 B12672.132;39701 B12672.95;40099 B12672.120;40269 B12672.96;40914 B12672.142;41074 B12672.105;41267 B12672.125;41407 B12672.106;41278 B12672.135;41414 B12672.107;41978 B12672.126;42035 B12672.108;42227 B12672.140;42287 B12672.109;42564 B12672.127;42684 B12672.110;42576 B12672.136;42696 B12672.111;42789 B12672.128;42836 B12672.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10752 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-79447) 8388608, degreeTerms% "10752 1;10753 -1;28202 -1;28854 -1;32787 -1;33028 -1;29464 -1;30159 -1;33984 -1;34302 -1;37151 -1;37452 -1;39360 -1;39713 -1;37655 -1;37764 -1;40111 -1;40279 -1;40914 -1;41074 -1;41267 -1;41407 -1;41278 -1;41414 -1;41978 -1;42035 -1;42227 -1;42287 -1;42564 -1;42684 -1;42576 -1;42696 -1;42789 -1;42836 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10753 B12672.80;28202 B12672.143;28854 B12672.97;32787 B12672.121;33028 B12672.98;29464 B12672.133;30159 B12672.99;33984 B12672.122;34302 B12672.100;37151 B12672.139;37452 B12672.101;39360 B12672.123;39713 B12672.102;37655 B12672.134;37764 B12672.103;40111 B12672.124;40279 B12672.104;40914 B12672.142;41074 B12672.105;41267 B12672.125;41407 B12672.106;41278 B12672.135;41414 B12672.107;41978 B12672.126;42035 B12672.108;42227 B12672.140;42287 B12672.109;42564 B12672.127;42684 B12672.110;42576 B12672.136;42696 B12672.111;42789 B12672.128;42836 B12672.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10759 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1108401) 67108864, degreeTerms% "10759 1;10765 -1;18797 -1;20603 -1;20612 -1;21356 -1;27378 -1;29575 -1;29587 -1;31995 -1;28847 -1;30151 -1;33021 -1;34292 -1;37444 -1;37756 -1;39702 -1;40270 -1;28868 -1;33031 -1;30163 -1;34305 -1;37454 -1;39715 -1;37766 -1;40281 -1;41076 -1;41408 -1;41417 -1;42036 -1;42291 -1;42689 -1;42702 -1;42842 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10765 B12672.80;18797 B12672.81;20603 B12672.82;20612 B12672.83;21356 B12672.84;27378 B12672.85;29575 B12672.86;29587 B12672.87;31995 B12672.88;28847 B12672.89;30151 B12672.90;33021 B12672.91;34292 B12672.92;37444 B12672.93;37756 B12672.94;39702 B12672.95;40270 B12672.96;28868 B12672.97;33031 B12672.98;30163 B12672.99;34305 B12672.100;37454 B12672.101;39715 B12672.102;37766 B12672.103;40281 B12672.104;41076 B12672.105;41408 B12672.106;41417 B12672.107;42036 B12672.108;42291 B12672.109;42689 B12672.110;42702 B12672.111;42842 B12672.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10759 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1241185) 33554432, degreeTerms% "10759 1;10764 -1;19661 -1;20603 -1;21259 -1;21356 -1;29041 -1;29575 -1;31852 -1;31995 -1;29414 -1;30151 -1;33976 -1;34292 -1;37647 -1;37756 -1;40100 -1;40270 -1;32790 -1;33031 -1;33987 -1;34305 -1;39362 -1;39715 -1;40113 -1;40281 -1;41269 -1;41408 -1;41980 -1;42036 -1;42569 -1;42689 -1;42795 -1;42842 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10764 B12672.80;19661 B12672.113;20603 B12672.82;21259 B12672.149;21356 B12672.84;29041 B12672.150;29575 B12672.86;31852 B12672.116;31995 B12672.88;29414 B12672.117;30151 B12672.90;33976 B12672.151;34292 B12672.92;37647 B12672.152;37756 B12672.94;40100 B12672.120;40270 B12672.96;32790 B12672.121;33031 B12672.98;33987 B12672.122;34305 B12672.100;39362 B12672.123;39715 B12672.102;40113 B12672.124;40281 B12672.104;41269 B12672.125;41408 B12672.106;41980 B12672.126;42036 B12672.108;42569 B12672.127;42689 B12672.110;42795 B12672.128;42842 B12672.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10759 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-290485) 16777216, degreeTerms% "10759 1;10763 -1;19675 -1;20612 -1;21259 -1;21356 -1;29050 -1;29587 -1;31852 -1;31995 -1;32779 -1;33021 -1;33976 -1;34292 -1;39350 -1;39702 -1;40100 -1;40270 -1;29430 -1;30163 -1;33987 -1;34305 -1;37657 -1;37766 -1;40113 -1;40281 -1;41281 -1;41417 -1;41980 -1;42036 -1;42582 -1;42702 -1;42795 -1;42842 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10763 B12672.80;19675 B12672.129;20612 B12672.83;21259 B12672.149;21356 B12672.84;29050 B12672.130;29587 B12672.87;31852 B12672.116;31995 B12672.88;32779 B12672.131;33021 B12672.91;33976 B12672.151;34292 B12672.92;39350 B12672.132;39702 B12672.95;40100 B12672.120;40270 B12672.96;29430 B12672.133;30163 B12672.99;33987 B12672.122;34305 B12672.100;37657 B12672.134;37766 B12672.103;40113 B12672.124;40281 B12672.104;41281 B12672.135;41417 B12672.107;41980 B12672.126;42036 B12672.108;42582 B12672.136;42702 B12672.111;42795 B12672.128;42842 B12672.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10759 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-727051) 33554432, degreeTerms% "10759 1;10762 -1;26485 -1;27378 -1;29041 -1;29575 -1;29050 -1;29587 -1;31852 -1;31995 -1;37133 -1;37444 -1;37647 -1;37756 -1;39350 -1;39702 -1;40100 -1;40270 -1;37163 -1;37454 -1;39362 -1;39715 -1;37657 -1;37766 -1;40113 -1;40281 -1;42231 -1;42291 -1;42569 -1;42689 -1;42582 -1;42702 -1;42795 -1;42842 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10762 B12672.80;26485 B12672.137;27378 B12672.85;29041 B12672.150;29575 B12672.86;29050 B12672.130;29587 B12672.87;31852 B12672.116;31995 B12672.88;37133 B12672.138;37444 B12672.93;37647 B12672.152;37756 B12672.94;39350 B12672.132;39702 B12672.95;40100 B12672.120;40270 B12672.96;37163 B12672.139;37454 B12672.101;39362 B12672.123;39715 B12672.102;37657 B12672.134;37766 B12672.103;40113 B12672.124;40281 B12672.104;42231 B12672.140;42291 B12672.109;42569 B12672.127;42689 B12672.110;42582 B12672.136;42702 B12672.111;42795 B12672.128;42842 B12672.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10759 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-419765) 16777216, degreeTerms% "10759 1;10761 -1;28195 -1;28847 -1;29414 -1;30151 -1;32779 -1;33021 -1;33976 -1;34292 -1;37133 -1;37444 -1;37647 -1;37756 -1;39350 -1;39702 -1;40100 -1;40270 -1;40916 -1;41076 -1;41269 -1;41408 -1;41281 -1;41417 -1;41980 -1;42036 -1;42231 -1;42291 -1;42569 -1;42689 -1;42582 -1;42702 -1;42795 -1;42842 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10761 B12672.80;28195 B12672.141;28847 B12672.89;29414 B12672.117;30151 B12672.90;32779 B12672.131;33021 B12672.91;33976 B12672.151;34292 B12672.92;37133 B12672.138;37444 B12672.93;37647 B12672.152;37756 B12672.94;39350 B12672.132;39702 B12672.95;40100 B12672.120;40270 B12672.96;40916 B12672.142;41076 B12672.105;41269 B12672.125;41408 B12672.106;41281 B12672.135;41417 B12672.107;41980 B12672.126;42036 B12672.108;42231 B12672.140;42291 B12672.109;42569 B12672.127;42689 B12672.110;42582 B12672.136;42702 B12672.111;42795 B12672.128;42842 B12672.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10759 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1365577) 67108864, degreeTerms% "10759 1;10760 -1;28214 -1;28868 -1;32790 -1;33031 -1;29430 -1;30163 -1;33987 -1;34305 -1;37163 -1;37454 -1;39362 -1;39715 -1;37657 -1;37766 -1;40113 -1;40281 -1;40916 -1;41076 -1;41269 -1;41408 -1;41281 -1;41417 -1;41980 -1;42036 -1;42231 -1;42291 -1;42569 -1;42689 -1;42582 -1;42702 -1;42795 -1;42842 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10760 B12672.80;28214 B12672.143;28868 B12672.97;32790 B12672.121;33031 B12672.98;29430 B12672.133;30163 B12672.99;33987 B12672.122;34305 B12672.100;37163 B12672.139;37454 B12672.101;39362 B12672.123;39715 B12672.102;37657 B12672.134;37766 B12672.103;40113 B12672.124;40281 B12672.104;40916 B12672.142;41076 B12672.105;41269 B12672.125;41408 B12672.106;41281 B12672.135;41417 B12672.107;41980 B12672.126;42036 B12672.108;42231 B12672.140;42291 B12672.109;42569 B12672.127;42689 B12672.110;42582 B12672.136;42702 B12672.111;42795 B12672.128;42842 B12672.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10766 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-479037) 33554432, degreeTerms% "10766 1;10772 -1;18798 -1;20604 -1;20615 -1;21357 -1;27378 -1;29576 -1;29591 -1;31996 -1;28848 -1;30153 -1;33022 -1;34294 -1;37444 -1;37757 -1;39703 -1;40271 -1;28873 -1;33035 -1;30168 -1;34311 -1;37457 -1;39719 -1;37770 -1;40286 -1;41078 -1;41409 -1;41422 -1;42037 -1;42292 -1;42690 -1;42705 -1;42843 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10772 B12672.80;18798 B12672.81;20604 B12672.82;20615 B12672.83;21357 B12672.84;27378 B12672.145;29576 B12672.86;29591 B12672.87;31996 B12672.88;28848 B12672.89;30153 B12672.90;33022 B12672.91;34294 B12672.92;37444 B12672.146;37757 B12672.94;39703 B12672.95;40271 B12672.96;28873 B12672.97;33035 B12672.98;30168 B12672.99;34311 B12672.100;37457 B12672.101;39719 B12672.102;37770 B12672.103;40286 B12672.104;41078 B12672.105;41409 B12672.147;41422 B12672.107;42037 B12672.148;42292 B12672.109;42690 B12672.110;42705 B12672.111;42843 B12672.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10766 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-756057) 67108864, degreeTerms% "10766 1;10771 -1;19662 -1;20604 -1;21260 -1;21357 -1;29040 -1;29576 -1;31853 -1;31996 -1;29415 -1;30153 -1;33978 -1;34294 -1;37646 -1;37757 -1;40102 -1;40271 -1;32795 -1;33035 -1;33993 -1;34311 -1;39366 -1;39719 -1;40118 -1;40286 -1;41272 -1;41409 -1;41983 -1;42037 -1;42570 -1;42690 -1;42796 -1;42843 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10771 B12672.80;19662 B12672.113;20604 B12672.82;21260 B12672.149;21357 B12672.84;29040 B12672.150;29576 B12672.86;31853 B12672.116;31996 B12672.88;29415 B12672.117;30153 B12672.90;33978 B12672.151;34294 B12672.92;37646 B12672.152;37757 B12672.94;40102 B12672.120;40271 B12672.96;32795 B12672.121;33035 B12672.98;33993 B12672.122;34311 B12672.100;39366 B12672.123;39719 B12672.102;40118 B12672.124;40286 B12672.104;41272 B12672.125;41409 B12672.147;41983 B12672.126;42037 B12672.148;42570 B12672.127;42690 B12672.110;42796 B12672.128;42843 B12672.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10766 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-111085) 8388608, degreeTerms% "10766 1;10770 -1;19709 -1;20615 -1;21260 -1;21357 -1;29054 -1;29591 -1;31853 -1;31996 -1;32780 -1;33022 -1;33978 -1;34294 -1;39351 -1;39703 -1;40102 -1;40271 -1;29475 -1;30168 -1;33993 -1;34311 -1;37661 -1;37770 -1;40118 -1;40286 -1;41286 -1;41422 -1;41983 -1;42037 -1;42585 -1;42705 -1;42796 -1;42843 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10770 B12672.80;19709 B12672.129;20615 B12672.83;21260 B12672.149;21357 B12672.84;29054 B12672.130;29591 B12672.87;31853 B12672.116;31996 B12672.88;32780 B12672.131;33022 B12672.91;33978 B12672.151;34294 B12672.92;39351 B12672.132;39703 B12672.95;40102 B12672.120;40271 B12672.96;29475 B12672.133;30168 B12672.99;33993 B12672.122;34311 B12672.100;37661 B12672.134;37770 B12672.103;40118 B12672.124;40286 B12672.104;41286 B12672.135;41422 B12672.107;41983 B12672.126;42037 B12672.148;42585 B12672.136;42705 B12672.111;42796 B12672.128;42843 B12672.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows12784
end
end
