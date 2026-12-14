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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917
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

@[expose] public section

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
