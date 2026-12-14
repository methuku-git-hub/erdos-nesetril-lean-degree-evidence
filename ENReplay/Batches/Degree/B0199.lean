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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919
public import ENReplay.Keys.P044
public import ENReplay.Keys.P062
public import ENReplay.Keys.P066

@[expose] public section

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
