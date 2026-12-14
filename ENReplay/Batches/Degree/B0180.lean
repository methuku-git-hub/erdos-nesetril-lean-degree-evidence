module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayCompact.Counts6Part019
public import EN.Certificate.ReplayDegreeMaskMoves.Rows11520
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P007
public import ENReplay.Keys.P018
public import ENReplay.Keys.P022
public import ENReplay.Keys.P026
public import ENReplay.Keys.P028
public import ENReplay.Keys.P031
public import ENReplay.Keys.P034
public import ENReplay.Keys.P036
public import ENReplay.Keys.P039
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows11520

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03692 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1336839) 67108864, degreeTerms% "03692 1;03693 -1;12220 -1;14201 -1;14167 -2;15336 -2;15286 -1;15731 -1;14371 -1;15564 -1;15591 -2;15860 -2;15830 -1;15909 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03693 B11520.0;12220 B11520.1;14167 B11520.2;14167 B11520.3;15286 B11520.4;14201 B11520.5;15336 B11520.6;15336 B11520.7;15731 B11520.8;14371 B11520.9;15591 B11520.10;15591 B11520.11;15830 B11520.12;15564 B11520.13;15860 B11520.14;15860 B11520.15;15909 B11520.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09419 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-371205) 67108864, degreeTerms% "09419 1;09424 -1;17905 -1;19865 -2;21078 -1;23125 -1;27253 -2;31261 -1;23143 -1;27263 -2;31268 -1;30719 -1;36995 -2;38117 -1;34850 -1;35430 -2;36120 -1;38688 -1;39741 -2;40296 -1;38695 -1;39751 -2;40304 -1;40527 -1;40795 -2;40887 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09424 B11520.17;17905 B11520.18;19865 B11520.19;19865 B11520.20;21078 B11520.21;23125 B11520.22;27253 B11520.23;27253 B11520.24;31261 B11520.25;23143 B11520.26;27263 B11520.27;27263 B11520.28;31268 B11520.29;30719 B11520.30;36995 B11520.31;36995 B11520.32;38117 B11520.33;34850 B11520.34;35430 B11520.35;35430 B11520.36;36120 B11520.37;38688 B11520.38;39741 B11520.39;39741 B11520.40;40296 B11520.41;38695 B11520.42;39751 B11520.43;39751 B11520.44;40304 B11520.45;40527 B11520.46;40795 B11520.47;40795 B11520.48;40887 B11520.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09419 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (6373) 8388608, degreeTerms% "09419 1;09423 -1;19364 -1;19865 -1;21007 -1;21078 -1;26922 -1;27253 -1;31111 -1;31261 -1;26941 -1;27263 -1;31118 -1;31268 -1;36924 -1;36995 -1;38078 -1;38117 -1;35230 -1;35430 -1;35978 -1;36120 -1;39636 -1;39741 -1;40220 -1;40296 -1;39646 -1;39751 -1;40228 -1;40304 -1;40719 -1;40795 -1;40851 -1;40887 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09423 B11520.50;19364 B11520.51;19865 B11520.19;21007 B11520.52;21078 B11520.21;26922 B11520.53;27253 B11520.23;31111 B11520.54;31261 B11520.25;26941 B11520.55;27263 B11520.27;31118 B11520.56;31268 B11520.29;36924 B11520.57;36995 B11520.31;38078 B11520.58;38117 B11520.33;35230 B11520.59;35430 B11520.35;35978 B11520.60;36120 B11520.37;39636 B11520.61;39741 B11520.39;40220 B11520.62;40296 B11520.41;39646 B11520.63;39751 B11520.43;40228 B11520.64;40304 B11520.45;40719 B11520.65;40795 B11520.47;40851 B11520.66;40887 B11520.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (6373) 8388608, degreeTerms% "09419 1;09423 -1;19364 -1;19865 -1;21007 -1;21078 -1;26922 -1;27253 -1;31111 -1;31261 -1;26941 -1;27263 -1;31118 -1;31268 -1;36924 -1;36995 -1;38078 -1;38117 -1;35230 -1;35430 -1;35978 -1;36120 -1;39636 -1;39741 -1;40220 -1;40296 -1;39646 -1;39751 -1;40228 -1;40304 -1;40719 -1;40795 -1;40851 -1;40887 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09419 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (204595) 33554432, degreeTerms% "09419 1;09422 -1;22618 -1;23125 -1;26922 -2;27253 -2;31111 -1;31261 -1;30374 -1;30719 -1;36924 -2;36995 -2;38078 -1;38117 -1;38627 -1;38688 -1;39636 -2;39741 -2;40220 -1;40296 -1;40481 -1;40527 -1;40719 -2;40795 -2;40851 -1;40887 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09422 B11520.17;22618 B11520.67;23125 B11520.22;26922 B11520.53;27253 B11520.23;26922 B11520.68;27253 B11520.24;31111 B11520.54;31261 B11520.25;30374 B11520.69;30719 B11520.30;36924 B11520.57;36995 B11520.31;36924 B11520.70;36995 B11520.32;38078 B11520.58;38117 B11520.33;38627 B11520.71;38688 B11520.38;39636 B11520.61;39741 B11520.39;39636 B11520.72;39741 B11520.40;40220 B11520.62;40296 B11520.41;40481 B11520.73;40527 B11520.46;40719 B11520.65;40795 B11520.47;40719 B11520.74;40795 B11520.48;40851 B11520.66;40887 B11520.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09419 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-101097) 67108864, degreeTerms% "09419 1;09421 -1;22634 -1;23143 -1;26941 -2;27263 -2;31118 -1;31268 -1;30374 -1;30719 -1;36924 -2;36995 -2;38078 -1;38117 -1;38634 -1;38695 -1;39646 -2;39751 -2;40228 -1;40304 -1;40481 -1;40527 -1;40719 -2;40795 -2;40851 -1;40887 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09421 B11520.17;22634 B11520.75;23143 B11520.26;26941 B11520.55;27263 B11520.27;26941 B11520.76;27263 B11520.28;31118 B11520.56;31268 B11520.29;30374 B11520.69;30719 B11520.30;36924 B11520.57;36995 B11520.31;36924 B11520.70;36995 B11520.32;38078 B11520.58;38117 B11520.33;38634 B11520.77;38695 B11520.42;39646 B11520.63;39751 B11520.43;39646 B11520.78;39751 B11520.44;40228 B11520.64;40304 B11520.45;40481 B11520.73;40527 B11520.46;40719 B11520.65;40795 B11520.47;40719 B11520.74;40795 B11520.48;40851 B11520.66;40887 B11520.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09419 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1245843) 67108864, degreeTerms% "09419 1;09420 -1;34765 -1;34850 -1;35230 -2;35430 -2;35978 -1;36120 -1;38627 -1;38688 -1;39636 -2;39741 -2;40220 -1;40296 -1;38634 -1;38695 -1;39646 -2;39751 -2;40228 -1;40304 -1;40481 -1;40527 -1;40719 -2;40795 -2;40851 -1;40887 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09420 B11520.17;34765 B11520.79;34850 B11520.34;35230 B11520.59;35430 B11520.35;35230 B11520.80;35430 B11520.36;35978 B11520.60;36120 B11520.37;38627 B11520.71;38688 B11520.38;39636 B11520.61;39741 B11520.39;39636 B11520.72;39741 B11520.40;40220 B11520.62;40296 B11520.41;38634 B11520.77;38695 B11520.42;39646 B11520.63;39751 B11520.43;39646 B11520.78;39751 B11520.44;40228 B11520.64;40304 B11520.45;40481 B11520.73;40527 B11520.46;40719 B11520.65;40795 B11520.47;40719 B11520.74;40795 B11520.48;40851 B11520.66;40887 B11520.49"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03740 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-27129) 2097152, degreeTerms% "03740 1;03744 -1;09431 -1;11705 -1;11724 -1;11937 -1;14082 -1;15319 -1;15344 -1;15760 -1;14208 -1;15376 -1;15401 -1;15788 -1;15539 -1;15852 -1;15867 -1;15924 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03744 B11520.0;09431 B11520.81;11705 B11520.82;11724 B11520.83;11937 B11520.84;14082 B11520.85;15319 B11520.86;15344 B11520.87;15760 B11520.88;14208 B11520.3;15376 B11520.89;15401 B11520.90;15788 B11520.8;15539 B11520.11;15852 B11520.12;15867 B11520.91;15924 B11520.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03740 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-197997) 33554432, degreeTerms% "03740 1;03745 -1;09430 -1;11705 -1;11722 -1;11937 -1;14080 -1;15319 -1;15341 -1;15760 -1;14206 -1;15376 -1;15398 -1;15788 -1;15536 -1;15852 -1;15863 -1;15924 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03745 B11520.0;09430 B11520.17;11705 B11520.82;11722 B11520.92;11937 B11520.84;14080 B11520.93;15319 B11520.86;15341 B11520.94;15760 B11520.88;14206 B11520.2;15376 B11520.89;15398 B11520.95;15788 B11520.8;15536 B11520.10;15852 B11520.12;15863 B11520.96;15924 B11520.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03740 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-392159) 33554432, degreeTerms% "03740 1;03743 -1;09485 -1;11724 -1;11722 -1;11937 -1;14251 -1;15344 -1;15341 -1;15760 -1;14324 -1;15401 -1;15398 -1;15788 -1;15641 -1;15867 -1;15863 -1;15924 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03743 B11520.0;09485 B11520.97;11722 B11520.92;11724 B11520.83;11937 B11520.84;14251 B11520.98;15341 B11520.94;15344 B11520.87;15760 B11520.88;14324 B11520.5;15398 B11520.95;15401 B11520.90;15788 B11520.8;15641 B11520.13;15863 B11520.96;15867 B11520.91;15924 B11520.16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03740 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-633049) 67108864, degreeTerms% "03740 1;03742 -1;12147 -1;14082 -1;14080 -1;15319 -1;14251 -1;15344 -1;15341 -1;15760 -1;14336 -1;15539 -1;15536 -1;15852 -1;15641 -1;15867 -1;15863 -1;15924 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03742 B11520.0;12147 B11520.99;14080 B11520.93;14082 B11520.85;15319 B11520.86;14251 B11520.98;15341 B11520.94;15344 B11520.87;15760 B11520.88;14336 B11520.100;15536 B11520.10;15539 B11520.11;15852 B11520.12;15641 B11520.13;15863 B11520.96;15867 B11520.91;15924 B11520.16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03740 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-802159) 67108864, degreeTerms% "03740 1;03741 -1;12233 -1;14208 -1;14206 -1;15376 -1;14324 -1;15401 -1;15398 -1;15788 -1;14336 -1;15539 -1;15536 -1;15852 -1;15641 -1;15867 -1;15863 -1;15924 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03741 B11520.0;12233 B11520.1;14206 B11520.2;14208 B11520.3;15376 B11520.89;14324 B11520.5;15398 B11520.95;15401 B11520.90;15788 B11520.8;14336 B11520.100;15536 B11520.10;15539 B11520.11;15852 B11520.12;15641 B11520.13;15863 B11520.96;15867 B11520.91;15924 B11520.16"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09425 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-107331) 33554432, degreeTerms% "09425 1;09431 -1;17906 -1;19866 -1;19869 -1;21079 -1;23123 -1;27252 -1;27256 -1;31262 -1;23144 -1;27264 -1;27268 -1;31270 -1;30715 -1;36993 -1;36996 -1;38118 -1;34851 -1;35432 -1;35434 -1;36122 -1;38689 -1;39742 -1;39744 -1;40297 -1;38697 -1;39753 -1;39755 -1;40306 -1;40528 -1;40796 -1;40798 -1;40888 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09431 B11520.17;17906 B11520.18;19866 B11520.19;19869 B11520.20;21079 B11520.21;23123 B11520.22;27252 B11520.23;27256 B11520.24;31262 B11520.25;23144 B11520.26;27264 B11520.27;27268 B11520.28;31270 B11520.29;30715 B11520.30;36993 B11520.31;36996 B11520.32;38118 B11520.33;34851 B11520.34;35432 B11520.35;35434 B11520.36;36122 B11520.37;38689 B11520.38;39742 B11520.39;39744 B11520.40;40297 B11520.41;38697 B11520.42;39753 B11520.43;39755 B11520.44;40306 B11520.45;40528 B11520.46;40796 B11520.47;40798 B11520.48;40888 B11520.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09425 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (327021) 67108864, degreeTerms% "09425 1;09430 -1;19370 -1;19866 -1;21008 -1;21079 -1;26921 -1;27252 -1;31112 -1;31262 -1;26942 -1;27264 -1;31121 -1;31270 -1;36922 -1;36993 -1;38080 -1;38118 -1;35241 -1;35432 -1;35980 -1;36122 -1;39637 -1;39742 -1;40221 -1;40297 -1;39648 -1;39753 -1;40230 -1;40306 -1;40720 -1;40796 -1;40852 -1;40888 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09430 B11520.17;19370 B11520.101;19866 B11520.19;21008 B11520.52;21079 B11520.21;26921 B11520.53;27252 B11520.23;31112 B11520.54;31262 B11520.25;26942 B11520.55;27264 B11520.27;31121 B11520.56;31270 B11520.29;36922 B11520.57;36993 B11520.31;38080 B11520.58;38118 B11520.33;35241 B11520.102;35432 B11520.35;35980 B11520.60;36122 B11520.37;39637 B11520.61;39742 B11520.39;40221 B11520.62;40297 B11520.41;39648 B11520.63;39753 B11520.43;40230 B11520.64;40306 B11520.45;40720 B11520.65;40796 B11520.47;40852 B11520.66;40888 B11520.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09425 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-334713) 33554432, degreeTerms% "09425 1;09429 -1;19373 -1;19869 -1;21008 -1;21079 -1;26925 -1;27256 -1;31112 -1;31262 -1;26946 -1;27268 -1;31121 -1;31270 -1;36926 -1;36996 -1;38080 -1;38118 -1;35243 -1;35434 -1;35980 -1;36122 -1;39639 -1;39744 -1;40221 -1;40297 -1;39650 -1;39755 -1;40230 -1;40306 -1;40722 -1;40798 -1;40852 -1;40888 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09429 B11520.17;19373 B11520.103;19869 B11520.20;21008 B11520.52;21079 B11520.21;26925 B11520.68;27256 B11520.24;31112 B11520.54;31262 B11520.25;26946 B11520.76;27268 B11520.28;31121 B11520.56;31270 B11520.29;36926 B11520.70;36996 B11520.32;38080 B11520.58;38118 B11520.33;35243 B11520.104;35434 B11520.36;35980 B11520.60;36122 B11520.37;39639 B11520.72;39744 B11520.40;40221 B11520.62;40297 B11520.41;39650 B11520.78;39755 B11520.44;40230 B11520.64;40306 B11520.45;40722 B11520.74;40798 B11520.48;40852 B11520.66;40888 B11520.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09425 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-8005) 16777216, degreeTerms% "09425 1;09428 -1;22616 -1;23123 -1;26921 -1;27252 -1;26925 -1;27256 -1;31112 -1;31262 -1;30370 -1;30715 -1;36922 -1;36993 -1;36926 -1;36996 -1;38080 -1;38118 -1;38628 -1;38689 -1;39637 -1;39742 -1;39639 -1;39744 -1;40221 -1;40297 -1;40482 -1;40528 -1;40720 -1;40796 -1;40722 -1;40798 -1;40852 -1;40888 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09428 B11520.17;22616 B11520.67;23123 B11520.22;26921 B11520.53;27252 B11520.23;26925 B11520.68;27256 B11520.24;31112 B11520.54;31262 B11520.25;30370 B11520.69;30715 B11520.30;36922 B11520.57;36993 B11520.31;36926 B11520.70;36996 B11520.32;38080 B11520.58;38118 B11520.33;38628 B11520.71;38689 B11520.38;39637 B11520.61;39742 B11520.39;39639 B11520.72;39744 B11520.40;40221 B11520.62;40297 B11520.41;40482 B11520.73;40528 B11520.46;40720 B11520.65;40796 B11520.47;40722 B11520.74;40798 B11520.48;40852 B11520.66;40888 B11520.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows11520
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11536

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09425 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (303289) 67108864, degreeTerms% "09425 1;09427 -1;22635 -1;23144 -1;26942 -1;27264 -1;26946 -1;27268 -1;31121 -1;31270 -1;30370 -1;30715 -1;36922 -1;36993 -1;36926 -1;36996 -1;38080 -1;38118 -1;38636 -1;38697 -1;39648 -1;39753 -1;39650 -1;39755 -1;40230 -1;40306 -1;40482 -1;40528 -1;40720 -1;40796 -1;40722 -1;40798 -1;40852 -1;40888 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09427 B11520.17;22635 B11520.75;23144 B11520.26;26942 B11520.55;27264 B11520.27;26946 B11520.76;27268 B11520.28;31121 B11520.56;31270 B11520.29;30370 B11520.69;30715 B11520.30;36922 B11520.57;36993 B11520.31;36926 B11520.70;36996 B11520.32;38080 B11520.58;38118 B11520.33;38636 B11520.77;38697 B11520.42;39648 B11520.63;39753 B11520.43;39650 B11520.78;39755 B11520.44;40230 B11520.64;40306 B11520.45;40482 B11520.73;40528 B11520.46;40720 B11520.65;40796 B11520.47;40722 B11520.74;40798 B11520.48;40852 B11520.66;40888 B11520.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09425 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (287519) 67108864, degreeTerms% "09425 1;09426 -1;34766 -1;34851 -1;35241 -1;35432 -1;35243 -1;35434 -1;35980 -1;36122 -1;38628 -1;38689 -1;39637 -1;39742 -1;39639 -1;39744 -1;40221 -1;40297 -1;38636 -1;38697 -1;39648 -1;39753 -1;39650 -1;39755 -1;40230 -1;40306 -1;40482 -1;40528 -1;40720 -1;40796 -1;40722 -1;40798 -1;40852 -1;40888 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09426 B11520.17;34766 B11520.79;34851 B11520.34;35241 B11520.102;35432 B11520.35;35243 B11520.104;35434 B11520.36;35980 B11520.60;36122 B11520.37;38628 B11520.71;38689 B11520.38;39637 B11520.61;39742 B11520.39;39639 B11520.72;39744 B11520.40;40221 B11520.62;40297 B11520.41;38636 B11520.77;38697 B11520.42;39648 B11520.63;39753 B11520.43;39650 B11520.78;39755 B11520.44;40230 B11520.64;40306 B11520.45;40482 B11520.73;40528 B11520.46;40720 B11520.65;40796 B11520.47;40722 B11520.74;40798 B11520.48;40852 B11520.66;40888 B11520.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03753 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1048723) 16777216, degreeTerms% "03753 1;03757 -1;09438 -1;11710 -1;11731 -1;11942 -1;14101 -1;15330 -1;15358 -1;15772 -1;14189 -1;15329 -1;15387 -1;15771 -1;15552 -1;15856 -1;15874 -1;15928 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03757 B11520.0;09438 B11520.105;11710 B11520.82;11731 B11520.106;11942 B11520.84;14189 B11520.85;15329 B11520.86;15387 B11520.87;15771 B11520.88;14101 B11520.3;15330 B11520.107;15358 B11520.90;15772 B11520.108;15552 B11520.109;15856 B11520.12;15874 B11520.110;15928 B11520.16"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03753 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-141225) 33554432, degreeTerms% "03753 1;03758 -1;09437 -1;11710 -1;11729 -1;11942 -1;14187 -1;15330 -1;15384 -1;15772 -1;14099 -1;15329 -1;15355 -1;15771 -1;15549 -1;15856 -1;15870 -1;15928 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03758 B11520.0;09437 B11520.17;11710 B11520.82;11729 B11520.92;11942 B11520.84;14099 B11520.93;15329 B11520.86;15355 B11520.94;15771 B11520.88;14187 B11520.2;15330 B11520.107;15384 B11520.95;15772 B11520.108;15549 B11520.10;15856 B11520.12;15870 B11520.96;15928 B11520.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03753 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-597989) 67108864, degreeTerms% "03753 1;03756 -1;09490 -1;11731 -1;11729 -1;11942 -1;14279 -1;15358 -1;15384 -1;15772 -1;14278 -1;15387 -1;15355 -1;15771 -1;15660 -1;15874 -1;15870 -1;15928 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03756 B11520.0;09490 B11520.97;11729 B11520.92;11731 B11520.106;11942 B11520.84;14278 B11520.98;15355 B11520.94;15387 B11520.87;15771 B11520.88;14279 B11520.111;15384 B11520.95;15358 B11520.90;15772 B11520.108;15660 B11520.13;15870 B11520.96;15874 B11520.110;15928 B11520.16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03753 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-10073425) 67108864, degreeTerms% "03753 1;03754 -1;12179 -1;14101 -1;14187 -1;15330 -1;14279 -1;15358 -1;15384 -1;15772 -1;14353 -1;15552 -1;15549 -1;15856 -1;15660 -1;15874 -1;15870 -1;15928 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03754 B11520.0;12179 B11520.112;14187 B11520.2;14101 B11520.3;15330 B11520.107;14279 B11520.111;15384 B11520.95;15358 B11520.90;15772 B11520.108;14353 B11520.100;15549 B11520.10;15552 B11520.109;15856 B11520.12;15660 B11520.13;15870 B11520.96;15874 B11520.110;15928 B11520.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03753 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-503541) 67108864, degreeTerms% "03753 1;03755 -1;12178 -1;14189 -1;14099 -1;15329 -1;14278 -1;15387 -1;15355 -1;15771 -1;14353 -1;15552 -1;15549 -1;15856 -1;15660 -1;15874 -1;15870 -1;15928 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03755 B11520.0;12178 B11520.99;14099 B11520.93;14189 B11520.85;15329 B11520.86;14278 B11520.98;15355 B11520.94;15387 B11520.87;15771 B11520.88;14353 B11520.100;15549 B11520.10;15552 B11520.109;15856 B11520.12;15660 B11520.13;15870 B11520.96;15874 B11520.110;15928 B11520.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09432 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-570435) 67108864, degreeTerms% "09432 1;09438 -1;17907 -1;19867 -1;19870 -1;21080 -1;23126 -1;27254 -1;27258 -1;31264 -1;23141 -1;27262 -1;27266 -1;31269 -1;30717 -1;36994 -1;36997 -1;38119 -1;34852 -1;35433 -1;35435 -1;36123 -1;38690 -1;39743 -1;39745 -1;40298 -1;38696 -1;39752 -1;39754 -1;40305 -1;40529 -1;40797 -1;40799 -1;40889 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09438 B11520.17;17907 B11520.18;19867 B11520.19;19870 B11520.20;21080 B11520.21;23126 B11520.22;27254 B11520.23;27258 B11520.24;31264 B11520.25;23141 B11520.26;27262 B11520.27;27266 B11520.28;31269 B11520.29;30717 B11520.30;36994 B11520.31;36997 B11520.32;38119 B11520.33;34852 B11520.34;35433 B11520.35;35435 B11520.36;36123 B11520.37;38690 B11520.38;39743 B11520.39;39745 B11520.40;40298 B11520.41;38696 B11520.42;39752 B11520.43;39754 B11520.44;40305 B11520.45;40529 B11520.46;40797 B11520.47;40799 B11520.48;40889 B11520.49"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09432 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-182029) 8388608, degreeTerms% "09432 1;09437 -1;19371 -1;19867 -1;21009 -1;21080 -1;26923 -1;27254 -1;31114 -1;31264 -1;26940 -1;27262 -1;31119 -1;31269 -1;36923 -1;36994 -1;38081 -1;38119 -1;35242 -1;35433 -1;35981 -1;36123 -1;39638 -1;39743 -1;40222 -1;40298 -1;39647 -1;39752 -1;40229 -1;40305 -1;40721 -1;40797 -1;40853 -1;40889 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09437 B11520.17;19371 B11520.101;19867 B11520.19;21009 B11520.52;21080 B11520.21;26923 B11520.53;27254 B11520.23;31114 B11520.54;31264 B11520.25;26940 B11520.55;27262 B11520.27;31119 B11520.56;31269 B11520.29;36923 B11520.57;36994 B11520.31;38081 B11520.58;38119 B11520.33;35242 B11520.102;35433 B11520.35;35981 B11520.60;36123 B11520.37;39638 B11520.61;39743 B11520.39;40222 B11520.62;40298 B11520.41;39647 B11520.63;39752 B11520.43;40229 B11520.64;40305 B11520.45;40721 B11520.65;40797 B11520.47;40853 B11520.66;40889 B11520.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09432 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1215539) 67108864, degreeTerms% "09432 1;09436 -1;19374 -1;19870 -1;21009 -1;21080 -1;26927 -1;27258 -1;31114 -1;31264 -1;26944 -1;27266 -1;31119 -1;31269 -1;36928 -1;36997 -1;38081 -1;38119 -1;35244 -1;35435 -1;35981 -1;36123 -1;39640 -1;39745 -1;40222 -1;40298 -1;39649 -1;39754 -1;40229 -1;40305 -1;40723 -1;40799 -1;40853 -1;40889 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09436 B11520.17;19374 B11520.103;19870 B11520.20;21009 B11520.52;21080 B11520.21;26927 B11520.68;27258 B11520.24;31114 B11520.54;31264 B11520.25;26944 B11520.76;27266 B11520.28;31119 B11520.56;31269 B11520.29;36928 B11520.70;36997 B11520.32;38081 B11520.58;38119 B11520.33;35244 B11520.104;35435 B11520.36;35981 B11520.60;36123 B11520.37;39640 B11520.72;39745 B11520.40;40222 B11520.62;40298 B11520.41;39649 B11520.78;39754 B11520.44;40229 B11520.64;40305 B11520.45;40723 B11520.74;40799 B11520.48;40853 B11520.66;40889 B11520.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09432 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-260365) 16777216, degreeTerms% "09432 1;09435 -1;22619 -1;23126 -1;26923 -1;27254 -1;26927 -1;27258 -1;31114 -1;31264 -1;30372 -1;30717 -1;36923 -1;36994 -1;36928 -1;36997 -1;38081 -1;38119 -1;38629 -1;38690 -1;39638 -1;39743 -1;39640 -1;39745 -1;40222 -1;40298 -1;40483 -1;40529 -1;40721 -1;40797 -1;40723 -1;40799 -1;40853 -1;40889 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09435 B11520.17;22619 B11520.67;23126 B11520.22;26923 B11520.53;27254 B11520.23;26927 B11520.68;27258 B11520.24;31114 B11520.54;31264 B11520.25;30372 B11520.69;30717 B11520.30;36923 B11520.57;36994 B11520.31;36928 B11520.70;36997 B11520.32;38081 B11520.58;38119 B11520.33;38629 B11520.71;38690 B11520.38;39638 B11520.61;39743 B11520.39;39640 B11520.72;39745 B11520.40;40222 B11520.62;40298 B11520.41;40483 B11520.73;40529 B11520.46;40721 B11520.65;40797 B11520.47;40723 B11520.74;40799 B11520.48;40853 B11520.66;40889 B11520.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09432 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-123087) 33554432, degreeTerms% "09432 1;09434 -1;22632 -1;23141 -1;26940 -1;27262 -1;26944 -1;27266 -1;31119 -1;31269 -1;30372 -1;30717 -1;36923 -1;36994 -1;36928 -1;36997 -1;38081 -1;38119 -1;38635 -1;38696 -1;39647 -1;39752 -1;39649 -1;39754 -1;40229 -1;40305 -1;40483 -1;40529 -1;40721 -1;40797 -1;40723 -1;40799 -1;40853 -1;40889 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09434 B11520.17;22632 B11520.75;23141 B11520.26;26940 B11520.55;27262 B11520.27;26944 B11520.76;27266 B11520.28;31119 B11520.56;31269 B11520.29;30372 B11520.69;30717 B11520.30;36923 B11520.57;36994 B11520.31;36928 B11520.70;36997 B11520.32;38081 B11520.58;38119 B11520.33;38635 B11520.77;38696 B11520.42;39647 B11520.63;39752 B11520.43;39649 B11520.78;39754 B11520.44;40229 B11520.64;40305 B11520.45;40483 B11520.73;40529 B11520.46;40721 B11520.65;40797 B11520.47;40723 B11520.74;40799 B11520.48;40853 B11520.66;40889 B11520.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09432 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1833) 8388608, degreeTerms% "09432 1;09433 -1;34767 -1;34852 -1;35242 -1;35433 -1;35244 -1;35435 -1;35981 -1;36123 -1;38629 -1;38690 -1;39638 -1;39743 -1;39640 -1;39745 -1;40222 -1;40298 -1;38635 -1;38696 -1;39647 -1;39752 -1;39649 -1;39754 -1;40229 -1;40305 -1;40483 -1;40529 -1;40721 -1;40797 -1;40723 -1;40799 -1;40853 -1;40889 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09433 B11520.17;34767 B11520.79;34852 B11520.34;35242 B11520.102;35433 B11520.35;35244 B11520.104;35435 B11520.36;35981 B11520.60;36123 B11520.37;38629 B11520.71;38690 B11520.38;39638 B11520.61;39743 B11520.39;39640 B11520.72;39745 B11520.40;40222 B11520.62;40298 B11520.41;38635 B11520.77;38696 B11520.42;39647 B11520.63;39752 B11520.43;39649 B11520.78;39754 B11520.44;40229 B11520.64;40305 B11520.45;40483 B11520.73;40529 B11520.46;40721 B11520.65;40797 B11520.47;40723 B11520.74;40799 B11520.48;40853 B11520.66;40889 B11520.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09439 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-214911) 8388608, degreeTerms% "09439 1;09443 -1;17908 -1;19877 -2;21081 -1;23151 -2;27269 -4;31272 -2;30733 -1;36998 -2;38120 -1;34842 -1;35421 -2;36112 -1;38698 -2;39756 -4;40307 -2;40530 -1;40800 -2;40890 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09443 B11520.17;17908 B11520.18;19877 B11520.19;19877 B11520.20;21081 B11520.21;23151 B11520.22;27269 B11520.113;27269 B11520.114;31272 B11520.25;23151 B11520.26;27269 B11520.115;27269 B11520.116;31272 B11520.29;30733 B11520.30;36998 B11520.31;36998 B11520.32;38120 B11520.33;34842 B11520.34;35421 B11520.35;35421 B11520.36;36112 B11520.37;38698 B11520.38;39756 B11520.39;39756 B11520.40;40307 B11520.41;38698 B11520.42;39756 B11520.43;39756 B11520.44;40307 B11520.45;40530 B11520.46;40800 B11520.47;40800 B11520.48;40890 B11520.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09439 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-415905) 16777216, degreeTerms% "09439 1;09442 -1;19375 -1;19877 -1;21011 -1;21081 -1;26947 -2;27269 -2;31123 -2;31272 -2;36937 -1;36998 -1;38084 -1;38120 -1;35233 -1;35421 -1;35970 -1;36112 -1;39651 -2;39756 -2;40231 -2;40307 -2;40724 -1;40800 -1;40854 -1;40890 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09442 B11520.50;19375 B11520.101;19877 B11520.19;21011 B11520.52;21081 B11520.21;26947 B11520.53;27269 B11520.113;31123 B11520.54;31272 B11520.25;26947 B11520.55;27269 B11520.115;31123 B11520.56;31272 B11520.29;36937 B11520.57;36998 B11520.31;38084 B11520.58;38120 B11520.33;35233 B11520.102;35421 B11520.35;35970 B11520.60;36112 B11520.37;39651 B11520.61;39756 B11520.39;40231 B11520.62;40307 B11520.41;39651 B11520.63;39756 B11520.43;40231 B11520.64;40307 B11520.45;40724 B11520.65;40800 B11520.47;40854 B11520.66;40890 B11520.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-415905) 16777216, degreeTerms% "09439 1;09442 -1;19375 -1;19877 -1;21011 -1;21081 -1;26947 -2;27269 -2;31123 -2;31272 -2;36937 -1;36998 -1;38084 -1;38120 -1;35233 -1;35421 -1;35970 -1;36112 -1;39651 -2;39756 -2;40231 -2;40307 -2;40724 -1;40800 -1;40854 -1;40890 -1"⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK14 H w D hD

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

end EN.Certificate.ReplayDegreeRows.Rows11536
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11552

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09439 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2598267) 67108864, degreeTerms% "09439 1;09441 -1;22636 -1;23151 -1;26947 -2;27269 -2;31123 -1;31272 -1;30382 -1;30733 -1;36937 -2;36998 -2;38084 -1;38120 -1;38637 -1;38698 -1;39651 -2;39756 -2;40231 -1;40307 -1;40484 -1;40530 -1;40724 -2;40800 -2;40854 -1;40890 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09441 B11520.117;22636 B11520.67;23151 B11520.22;26947 B11520.53;27269 B11520.113;26947 B11520.68;27269 B11520.114;31123 B11520.54;31272 B11520.25;30382 B11520.69;30733 B11520.30;36937 B11520.57;36998 B11520.31;36937 B11520.70;36998 B11520.32;38084 B11520.58;38120 B11520.33;38637 B11520.71;38698 B11520.38;39651 B11520.61;39756 B11520.39;39651 B11520.72;39756 B11520.40;40231 B11520.62;40307 B11520.41;40484 B11520.73;40530 B11520.46;40724 B11520.65;40800 B11520.47;40724 B11520.74;40800 B11520.48;40854 B11520.66;40890 B11520.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-2598267) 67108864, degreeTerms% "09439 1;09441 -1;22636 -1;23151 -1;26947 -2;27269 -2;31123 -1;31272 -1;30382 -1;30733 -1;36937 -2;36998 -2;38084 -1;38120 -1;38637 -1;38698 -1;39651 -2;39756 -2;40231 -1;40307 -1;40484 -1;40530 -1;40724 -2;40800 -2;40854 -1;40890 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09439 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2049353) 67108864, degreeTerms% "09439 1;09440 -1;34758 -1;34842 -1;35233 -2;35421 -2;35970 -1;36112 -1;38637 -2;38698 -2;39651 -4;39756 -4;40231 -2;40307 -2;40484 -1;40530 -1;40724 -2;40800 -2;40854 -1;40890 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09440 B11520.17;34758 B11520.79;34842 B11520.34;35233 B11520.102;35421 B11520.35;35233 B11520.104;35421 B11520.36;35970 B11520.60;36112 B11520.37;38637 B11520.71;38698 B11520.38;39651 B11520.61;39756 B11520.39;39651 B11520.72;39756 B11520.40;40231 B11520.62;40307 B11520.41;38637 B11520.77;38698 B11520.42;39651 B11520.63;39756 B11520.43;39651 B11520.78;39756 B11520.44;40231 B11520.64;40307 B11520.45;40484 B11520.73;40530 B11520.46;40724 B11520.65;40800 B11520.47;40724 B11520.74;40800 B11520.48;40854 B11520.66;40890 B11520.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09444 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-283947) 67108864, degreeTerms% "09444 1;09448 -1;17910 -1;19878 -2;21082 -1;23154 -2;27270 -4;31273 -2;30736 -1;36999 -2;38121 -1;34845 -1;35423 -2;36114 -1;38701 -2;39760 -4;40311 -2;40533 -1;40804 -2;40892 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09448 B11520.17;17910 B11520.18;19878 B11520.19;19878 B11520.20;21082 B11520.21;23154 B11520.22;27270 B11520.113;27270 B11520.114;31273 B11520.25;23154 B11520.26;27270 B11520.115;27270 B11520.116;31273 B11520.29;30736 B11520.30;36999 B11520.118;36999 B11520.119;38121 B11520.33;34845 B11520.34;35423 B11520.35;35423 B11520.36;36114 B11520.37;38701 B11520.38;39760 B11520.39;39760 B11520.40;40311 B11520.41;38701 B11520.42;39760 B11520.43;39760 B11520.44;40311 B11520.45;40533 B11520.46;40804 B11520.47;40804 B11520.48;40892 B11520.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09444 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-425631) 67108864, degreeTerms% "09444 1;09447 -1;19365 -1;19878 -1;21012 -1;21082 -1;26949 -2;27270 -2;31124 -2;31273 -2;36939 -1;36999 -1;38085 -1;38121 -1;35229 -1;35423 -1;35972 -1;36114 -1;39655 -2;39760 -2;40235 -2;40311 -2;40728 -1;40804 -1;40856 -1;40892 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09447 B11520.50;19365 B11520.51;19878 B11520.19;21012 B11520.52;21082 B11520.21;26949 B11520.53;27270 B11520.113;31124 B11520.54;31273 B11520.25;26949 B11520.55;27270 B11520.115;31124 B11520.56;31273 B11520.29;36939 B11520.57;36999 B11520.118;38085 B11520.58;38121 B11520.33;35229 B11520.59;35423 B11520.35;35972 B11520.60;36114 B11520.37;39655 B11520.61;39760 B11520.39;40235 B11520.62;40311 B11520.41;39655 B11520.63;39760 B11520.43;40235 B11520.64;40311 B11520.45;40728 B11520.65;40804 B11520.47;40856 B11520.66;40892 B11520.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-425631) 67108864, degreeTerms% "09444 1;09447 -1;19365 -1;19878 -1;21012 -1;21082 -1;26949 -2;27270 -2;31124 -2;31273 -2;36939 -1;36999 -1;38085 -1;38121 -1;35229 -1;35423 -1;35972 -1;36114 -1;39655 -2;39760 -2;40235 -2;40311 -2;40728 -1;40804 -1;40856 -1;40892 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09444 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-178669) 16777216, degreeTerms% "09444 1;09446 -1;22639 -1;23154 -1;26949 -2;27270 -2;31124 -1;31273 -1;30385 -1;30736 -1;36939 -2;36999 -2;38085 -1;38121 -1;38640 -1;38701 -1;39655 -2;39760 -2;40235 -1;40311 -1;40487 -1;40533 -1;40728 -2;40804 -2;40856 -1;40892 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09446 B11520.117;22639 B11520.67;23154 B11520.22;26949 B11520.53;27270 B11520.113;26949 B11520.68;27270 B11520.114;31124 B11520.54;31273 B11520.25;30385 B11520.69;30736 B11520.30;36939 B11520.57;36999 B11520.118;36939 B11520.70;36999 B11520.119;38085 B11520.58;38121 B11520.33;38640 B11520.71;38701 B11520.38;39655 B11520.61;39760 B11520.39;39655 B11520.72;39760 B11520.40;40235 B11520.62;40311 B11520.41;40487 B11520.73;40533 B11520.46;40728 B11520.65;40804 B11520.47;40728 B11520.74;40804 B11520.48;40856 B11520.66;40892 B11520.49"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-178669) 16777216, degreeTerms% "09444 1;09446 -1;22639 -1;23154 -1;26949 -2;27270 -2;31124 -1;31273 -1;30385 -1;30736 -1;36939 -2;36999 -2;38085 -1;38121 -1;38640 -1;38701 -1;39655 -2;39760 -2;40235 -1;40311 -1;40487 -1;40533 -1;40728 -2;40804 -2;40856 -1;40892 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09444 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-605895) 67108864, degreeTerms% "09444 1;09445 -1;34760 -1;34845 -1;35229 -2;35423 -2;35972 -1;36114 -1;38640 -2;38701 -2;39655 -4;39760 -4;40235 -2;40311 -2;40487 -1;40533 -1;40728 -2;40804 -2;40856 -1;40892 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09445 B11520.17;34760 B11520.79;34845 B11520.34;35229 B11520.59;35423 B11520.35;35229 B11520.80;35423 B11520.36;35972 B11520.60;36114 B11520.37;38640 B11520.71;38701 B11520.38;39655 B11520.61;39760 B11520.39;39655 B11520.72;39760 B11520.40;40235 B11520.62;40311 B11520.41;38640 B11520.77;38701 B11520.42;39655 B11520.63;39760 B11520.43;39655 B11520.78;39760 B11520.44;40235 B11520.64;40311 B11520.45;40487 B11520.73;40533 B11520.46;40728 B11520.65;40804 B11520.47;40728 B11520.74;40804 B11520.48;40856 B11520.66;40892 B11520.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09449 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-64439) 4194304, degreeTerms% "09449 1;09455 -1;17911 -1;19879 -1;19881 -1;21083 -1;23152 -1;27270 -1;27272 -1;31274 -1;23155 -1;27271 -1;27273 -1;31275 -1;30734 -1;36999 -1;37000 -1;38122 -1;34846 -1;35425 -1;35426 -1;36116 -1;38702 -1;39761 -1;39763 -1;40312 -1;38703 -1;39762 -1;39764 -1;40313 -1;40534 -1;40805 -1;40806 -1;40893 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09455 B11520.17;17911 B11520.18;19879 B11520.19;19881 B11520.20;21083 B11520.21;23152 B11520.22;27270 B11520.23;27272 B11520.114;31274 B11520.25;23155 B11520.26;27271 B11520.27;27273 B11520.116;31275 B11520.29;30734 B11520.30;36999 B11520.31;37000 B11520.32;38122 B11520.33;34846 B11520.34;35425 B11520.35;35426 B11520.36;36116 B11520.37;38702 B11520.38;39761 B11520.39;39763 B11520.40;40312 B11520.41;38703 B11520.42;39762 B11520.43;39764 B11520.44;40313 B11520.45;40534 B11520.46;40805 B11520.47;40806 B11520.48;40893 B11520.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09449 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-660083) 33554432, degreeTerms% "09449 1;09454 -1;19372 -1;19879 -1;21013 -1;21083 -1;26948 -1;27270 -1;31125 -1;31274 -1;26950 -1;27271 -1;31127 -1;31275 -1;36938 -1;36999 -1;38087 -1;38122 -1;35236 -1;35425 -1;35974 -1;36116 -1;39656 -1;39761 -1;40236 -1;40312 -1;39657 -1;39762 -1;40237 -1;40313 -1;40729 -1;40805 -1;40857 -1;40893 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09454 B11520.17;19372 B11520.51;19879 B11520.19;21013 B11520.52;21083 B11520.21;26948 B11520.53;27270 B11520.23;31125 B11520.54;31274 B11520.25;26950 B11520.55;27271 B11520.27;31127 B11520.56;31275 B11520.29;36938 B11520.57;36999 B11520.31;38087 B11520.58;38122 B11520.33;35236 B11520.102;35425 B11520.35;35974 B11520.60;36116 B11520.37;39656 B11520.61;39761 B11520.39;40236 B11520.62;40312 B11520.41;39657 B11520.63;39762 B11520.43;40237 B11520.64;40313 B11520.45;40729 B11520.65;40805 B11520.47;40857 B11520.66;40893 B11520.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09449 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1010771) 33554432, degreeTerms% "09449 1;09453 -1;19377 -1;19881 -1;21013 -1;21083 -1;26952 -1;27272 -1;31125 -1;31274 -1;26954 -1;27273 -1;31127 -1;31275 -1;36941 -1;37000 -1;38087 -1;38122 -1;35237 -1;35426 -1;35974 -1;36116 -1;39658 -1;39763 -1;40236 -1;40312 -1;39659 -1;39764 -1;40237 -1;40313 -1;40730 -1;40806 -1;40857 -1;40893 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09453 B11520.17;19377 B11520.103;19881 B11520.20;21013 B11520.52;21083 B11520.21;26952 B11520.68;27272 B11520.114;31125 B11520.54;31274 B11520.25;26954 B11520.76;27273 B11520.116;31127 B11520.56;31275 B11520.29;36941 B11520.70;37000 B11520.32;38087 B11520.58;38122 B11520.33;35237 B11520.104;35426 B11520.36;35974 B11520.60;36116 B11520.37;39658 B11520.72;39763 B11520.40;40236 B11520.62;40312 B11520.41;39659 B11520.78;39764 B11520.44;40237 B11520.64;40313 B11520.45;40730 B11520.74;40806 B11520.48;40857 B11520.66;40893 B11520.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09449 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1774721) 67108864, degreeTerms% "09449 1;09452 -1;22637 -1;23152 -1;26948 -1;27270 -1;26952 -1;27272 -1;31125 -1;31274 -1;30383 -1;30734 -1;36938 -1;36999 -1;36941 -1;37000 -1;38087 -1;38122 -1;38641 -1;38702 -1;39656 -1;39761 -1;39658 -1;39763 -1;40236 -1;40312 -1;40488 -1;40534 -1;40729 -1;40805 -1;40730 -1;40806 -1;40857 -1;40893 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09452 B11520.17;22637 B11520.67;23152 B11520.22;26948 B11520.53;27270 B11520.23;26952 B11520.68;27272 B11520.114;31125 B11520.54;31274 B11520.25;30383 B11520.69;30734 B11520.30;36938 B11520.57;36999 B11520.31;36941 B11520.70;37000 B11520.32;38087 B11520.58;38122 B11520.33;38641 B11520.71;38702 B11520.38;39656 B11520.61;39761 B11520.39;39658 B11520.72;39763 B11520.40;40236 B11520.62;40312 B11520.41;40488 B11520.73;40534 B11520.46;40729 B11520.65;40805 B11520.47;40730 B11520.74;40806 B11520.48;40857 B11520.66;40893 B11520.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09449 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1762731) 67108864, degreeTerms% "09449 1;09451 -1;22640 -1;23155 -1;26950 -1;27271 -1;26954 -1;27273 -1;31127 -1;31275 -1;30383 -1;30734 -1;36938 -1;36999 -1;36941 -1;37000 -1;38087 -1;38122 -1;38642 -1;38703 -1;39657 -1;39762 -1;39659 -1;39764 -1;40237 -1;40313 -1;40488 -1;40534 -1;40729 -1;40805 -1;40730 -1;40806 -1;40857 -1;40893 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09451 B11520.17;22640 B11520.75;23155 B11520.26;26950 B11520.55;27271 B11520.27;26954 B11520.76;27273 B11520.116;31127 B11520.56;31275 B11520.29;30383 B11520.69;30734 B11520.30;36938 B11520.57;36999 B11520.31;36941 B11520.70;37000 B11520.32;38087 B11520.58;38122 B11520.33;38642 B11520.77;38703 B11520.42;39657 B11520.63;39762 B11520.43;39659 B11520.78;39764 B11520.44;40237 B11520.64;40313 B11520.45;40488 B11520.73;40534 B11520.46;40729 B11520.65;40805 B11520.47;40730 B11520.74;40806 B11520.48;40857 B11520.66;40893 B11520.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09449 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1027065) 33554432, degreeTerms% "09449 1;09450 -1;34761 -1;34846 -1;35236 -1;35425 -1;35237 -1;35426 -1;35974 -1;36116 -1;38641 -1;38702 -1;39656 -1;39761 -1;39658 -1;39763 -1;40236 -1;40312 -1;38642 -1;38703 -1;39657 -1;39762 -1;39659 -1;39764 -1;40237 -1;40313 -1;40488 -1;40534 -1;40729 -1;40805 -1;40730 -1;40806 -1;40857 -1;40893 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09450 B11520.17;34761 B11520.79;34846 B11520.34;35236 B11520.102;35425 B11520.35;35237 B11520.104;35426 B11520.36;35974 B11520.60;36116 B11520.37;38641 B11520.71;38702 B11520.38;39656 B11520.61;39761 B11520.39;39658 B11520.72;39763 B11520.40;40236 B11520.62;40312 B11520.41;38642 B11520.77;38703 B11520.42;39657 B11520.63;39762 B11520.43;39659 B11520.78;39764 B11520.44;40237 B11520.64;40313 B11520.45;40488 B11520.73;40534 B11520.46;40729 B11520.65;40805 B11520.47;40730 B11520.74;40806 B11520.48;40857 B11520.66;40893 B11520.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03645 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-280711) 33554432, degreeTerms% "03645 1;03647 -1;09460 -1;11640 -2;11906 -1;14306 -2;15293 -4;15702 -2;15698 -1;15836 -2;15889 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03647 B11520.0;09460 B11520.97;11640 B11520.92;11640 B11520.83;11906 B11520.84;14306 B11520.98;15293 B11520.120;15293 B11520.121;15702 B11520.88;14306 B11520.5;15293 B11520.6;15293 B11520.7;15702 B11520.8;15698 B11520.13;15836 B11520.14;15836 B11520.15;15889 B11520.122"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11552
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11568

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03645 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-422963) 67108864, degreeTerms% "03645 1;03650 -1;09361 -1;11640 -1;11609 -1;11906 -1;14105 -2;15293 -2;15262 -2;15702 -2;15567 -1;15836 -1;15820 -1;15889 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03650 B11520.123;09361 B11520.17;11609 B11520.82;11640 B11520.92;11906 B11520.84;14105 B11520.93;15262 B11520.86;15293 B11520.120;15702 B11520.88;14105 B11520.2;15262 B11520.89;15293 B11520.6;15702 B11520.8;15567 B11520.10;15820 B11520.124;15836 B11520.14;15889 B11520.122"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-422963) 67108864, degreeTerms% "03645 1;03650 -1;09361 -1;11640 -1;11609 -1;11906 -1;14105 -2;15293 -2;15262 -2;15702 -2;15567 -1;15836 -1;15820 -1;15889 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03645 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-176185) 16777216, degreeTerms% "03645 1;03646 -1;12201 -1;14306 -1;14105 -2;15293 -2;15262 -1;15702 -1;14391 -1;15698 -1;15567 -2;15836 -2;15820 -1;15889 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03646 B11520.125;12201 B11520.99;14105 B11520.93;14105 B11520.85;15262 B11520.86;14306 B11520.98;15293 B11520.120;15293 B11520.121;15702 B11520.88;14391 B11520.100;15567 B11520.10;15567 B11520.11;15820 B11520.124;15698 B11520.13;15836 B11520.14;15836 B11520.15;15889 B11520.122"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-176185) 16777216, degreeTerms% "03645 1;03646 -1;12201 -1;14306 -1;14105 -2;15293 -2;15262 -1;15702 -1;14391 -1;15698 -1;15567 -2;15836 -2;15820 -1;15889 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09456 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1157913) 67108864, degreeTerms% "09456 1;09460 -1;17912 -1;19882 -2;21084 -1;23165 -2;27274 -4;31277 -2;30747 -1;37001 -2;38123 -1;34854 -1;35437 -2;36125 -1;38713 -2;39786 -4;40332 -2;40544 -1;40825 -2;40894 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09460 B11520.17;17912 B11520.18;19882 B11520.19;19882 B11520.20;21084 B11520.21;23165 B11520.22;27274 B11520.113;27274 B11520.114;31277 B11520.25;23165 B11520.26;27274 B11520.115;27274 B11520.116;31277 B11520.29;30747 B11520.30;37001 B11520.118;37001 B11520.119;38123 B11520.33;34854 B11520.34;35437 B11520.35;35437 B11520.36;36125 B11520.37;38713 B11520.38;39786 B11520.39;39786 B11520.40;40332 B11520.41;38713 B11520.42;39786 B11520.43;39786 B11520.44;40332 B11520.45;40544 B11520.46;40825 B11520.47;40825 B11520.48;40894 B11520.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09456 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-93089) 8388608, degreeTerms% "09456 1;09459 -1;19360 -1;19882 -1;21015 -1;21084 -1;26962 -2;27274 -2;31129 -2;31277 -2;36951 -1;37001 -1;38089 -1;38123 -1;35225 -1;35437 -1;35983 -1;36125 -1;39681 -2;39786 -2;40256 -2;40332 -2;40749 -1;40825 -1;40858 -1;40894 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09459 B11520.50;19360 B11520.51;19882 B11520.19;21015 B11520.52;21084 B11520.21;26962 B11520.53;27274 B11520.113;31129 B11520.54;31277 B11520.25;26962 B11520.55;27274 B11520.115;31129 B11520.56;31277 B11520.29;36951 B11520.57;37001 B11520.118;38089 B11520.58;38123 B11520.33;35225 B11520.59;35437 B11520.35;35983 B11520.60;36125 B11520.37;39681 B11520.61;39786 B11520.39;40256 B11520.62;40332 B11520.41;39681 B11520.63;39786 B11520.43;40256 B11520.64;40332 B11520.45;40749 B11520.65;40825 B11520.47;40858 B11520.66;40894 B11520.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-93089) 8388608, degreeTerms% "09456 1;09459 -1;19360 -1;19882 -1;21015 -1;21084 -1;26962 -2;27274 -2;31129 -2;31277 -2;36951 -1;37001 -1;38089 -1;38123 -1;35225 -1;35437 -1;35983 -1;36125 -1;39681 -2;39786 -2;40256 -2;40332 -2;40749 -1;40825 -1;40858 -1;40894 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09456 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-235155) 33554432, degreeTerms% "09456 1;09458 -1;22650 -1;23165 -1;26962 -2;27274 -2;31129 -1;31277 -1;30396 -1;30747 -1;36951 -2;37001 -2;38089 -1;38123 -1;38652 -1;38713 -1;39681 -2;39786 -2;40256 -1;40332 -1;40498 -1;40544 -1;40749 -2;40825 -2;40858 -1;40894 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09458 B11520.117;22650 B11520.67;23165 B11520.22;26962 B11520.53;27274 B11520.113;26962 B11520.68;27274 B11520.114;31129 B11520.54;31277 B11520.25;30396 B11520.69;30747 B11520.30;36951 B11520.57;37001 B11520.118;36951 B11520.70;37001 B11520.119;38089 B11520.58;38123 B11520.33;38652 B11520.71;38713 B11520.38;39681 B11520.61;39786 B11520.39;39681 B11520.72;39786 B11520.40;40256 B11520.62;40332 B11520.41;40498 B11520.73;40544 B11520.46;40749 B11520.65;40825 B11520.47;40749 B11520.74;40825 B11520.48;40858 B11520.66;40894 B11520.49"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-235155) 33554432, degreeTerms% "09456 1;09458 -1;22650 -1;23165 -1;26962 -2;27274 -2;31129 -1;31277 -1;30396 -1;30747 -1;36951 -2;37001 -2;38089 -1;38123 -1;38652 -1;38713 -1;39681 -2;39786 -2;40256 -1;40332 -1;40498 -1;40544 -1;40749 -2;40825 -2;40858 -1;40894 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09456 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-829777) 67108864, degreeTerms% "09456 1;09457 -1;34769 -1;34854 -1;35225 -2;35437 -2;35983 -1;36125 -1;38652 -2;38713 -2;39681 -4;39786 -4;40256 -2;40332 -2;40498 -1;40544 -1;40749 -2;40825 -2;40858 -1;40894 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09457 B11520.17;34769 B11520.79;34854 B11520.34;35225 B11520.59;35437 B11520.35;35225 B11520.80;35437 B11520.36;35983 B11520.60;36125 B11520.37;38652 B11520.71;38713 B11520.38;39681 B11520.61;39786 B11520.39;39681 B11520.72;39786 B11520.40;40256 B11520.62;40332 B11520.41;38652 B11520.77;38713 B11520.42;39681 B11520.63;39786 B11520.43;39681 B11520.78;39786 B11520.44;40256 B11520.64;40332 B11520.45;40498 B11520.73;40544 B11520.46;40749 B11520.65;40825 B11520.47;40749 B11520.74;40825 B11520.48;40858 B11520.66;40894 B11520.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03671 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1693753) 67108864, degreeTerms% "03671 1;03674 -1;09467 -1;11647 -1;11678 -1;11915 -1;14267 -1;15298 -1;15343 -1;15713 -1;14313 -1;15312 -1;15350 -1;15719 -1;15676 -1;15846 -1;15866 -1;15899 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03674 B11520.0;09467 B11520.97;11647 B11520.92;11678 B11520.83;11915 B11520.84;14267 B11520.98;15298 B11520.120;15343 B11520.121;15713 B11520.88;14313 B11520.5;15312 B11520.6;15350 B11520.7;15719 B11520.8;15676 B11520.13;15846 B11520.96;15866 B11520.15;15899 B11520.122"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03671 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-86961) 4194304, degreeTerms% "03671 1;03683 -1;09373 -1;11647 -1;11621 -1;11915 -1;14060 -1;15298 -1;15267 -1;15713 -1;14118 -1;15312 -1;15274 -1;15719 -1;15522 -1;15846 -1;15823 -1;15899 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03683 B11520.0;09373 B11520.17;11621 B11520.82;11647 B11520.92;11915 B11520.84;14060 B11520.93;15267 B11520.86;15298 B11520.120;15713 B11520.88;14118 B11520.2;15274 B11520.89;15312 B11520.6;15719 B11520.8;15522 B11520.10;15823 B11520.124;15846 B11520.96;15899 B11520.122"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03671 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-266669) 16777216, degreeTerms% "03671 1;03678 -1;09392 -1;11678 -1;11621 -1;11915 -1;14132 -1;15343 -1;15267 -1;15713 -1;14160 -1;15350 -1;15274 -1;15719 -1;15584 -1;15866 -1;15823 -1;15899 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03678 B11520.0;09392 B11520.81;11621 B11520.82;11678 B11520.83;11915 B11520.84;14132 B11520.85;15267 B11520.86;15343 B11520.121;15713 B11520.88;14160 B11520.3;15274 B11520.89;15350 B11520.7;15719 B11520.8;15584 B11520.11;15823 B11520.124;15866 B11520.15;15899 B11520.122"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03671 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-283445) 16777216, degreeTerms% "03671 1;03673 -1;12158 -1;14267 -1;14060 -1;15298 -1;14132 -1;15343 -1;15267 -1;15713 -1;14363 -1;15676 -1;15522 -1;15846 -1;15584 -1;15866 -1;15823 -1;15899 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03673 B11520.0;12158 B11520.99;14060 B11520.93;14132 B11520.85;15267 B11520.86;14267 B11520.98;15298 B11520.120;15343 B11520.121;15713 B11520.88;14363 B11520.100;15522 B11520.10;15584 B11520.11;15823 B11520.124;15676 B11520.13;15846 B11520.96;15866 B11520.15;15899 B11520.122"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03671 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1226627) 33554432, degreeTerms% "03671 1;03672 -1;12213 -1;14313 -1;14118 -1;15312 -1;14160 -1;15350 -1;15274 -1;15719 -1;14363 -1;15676 -1;15522 -1;15846 -1;15584 -1;15866 -1;15823 -1;15899 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03672 B11520.0;12213 B11520.1;14118 B11520.2;14160 B11520.3;15274 B11520.89;14313 B11520.5;15312 B11520.6;15350 B11520.7;15719 B11520.8;14363 B11520.100;15522 B11520.10;15584 B11520.11;15823 B11520.124;15676 B11520.13;15846 B11520.96;15866 B11520.15;15899 B11520.122"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09461 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-310853) 67108864, degreeTerms% "09461 1;09467 -1;17913 -1;19883 -1;19885 -1;21085 -1;23159 -1;27275 -1;27278 -1;31278 -1;23166 -1;27277 -1;27279 -1;31279 -1;30743 -1;37003 -1;37004 -1;38125 -1;34855 -1;35439 -1;35440 -1;36127 -1;38714 -1;39787 -1;39789 -1;40333 -1;38715 -1;39788 -1;39790 -1;40334 -1;40545 -1;40826 -1;40827 -1;40895 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09467 B11520.17;17913 B11520.18;19883 B11520.19;19885 B11520.20;21085 B11520.21;23159 B11520.22;27275 B11520.113;27278 B11520.114;31278 B11520.25;23166 B11520.26;27277 B11520.115;27279 B11520.116;31279 B11520.29;30743 B11520.30;37003 B11520.31;37004 B11520.119;38125 B11520.33;34855 B11520.34;35439 B11520.35;35440 B11520.36;36127 B11520.37;38714 B11520.38;39787 B11520.39;39789 B11520.40;40333 B11520.41;38715 B11520.42;39788 B11520.43;39790 B11520.44;40334 B11520.45;40545 B11520.46;40826 B11520.47;40827 B11520.48;40895 B11520.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11568
end
