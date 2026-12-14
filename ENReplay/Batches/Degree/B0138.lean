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
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayDegreeMaskMoves.Rows08832
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P004
public import ENReplay.Keys.P009
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P033
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127
public import ENReplay.Keys.P010
public import ENReplay.Keys.P016
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955
public import ENReplay.Keys.P034
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P045
public import ENReplay.Keys.P057

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows08832

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01711 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-274537) 16777216, degreeTerms% "01711 1;01718 -1;04368 -1;04454 -1;07851 -1;08115 -1;07829 -2;08079 -2;11211 -2;11540 -2;11204 -1;11533 -1;11828 -1;11889 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01718 B08832.0;04368 B08832.1;04454 B08832.2;07829 B08832.3;08079 B08832.4;07829 B08832.5;08079 B08832.6;11204 B08832.7;11533 B08832.8;07851 B08832.9;08115 B08832.10;11211 B08832.11;11540 B08832.12;11211 B08832.13;11540 B08832.14;11828 B08832.15;11889 B08832.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01711 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-5027159) 67108864, degreeTerms% "01711 1;01712 -1;07448 -1;07791 -1;07851 -1;08115 -1;10941 -2;11130 -2;11211 -2;11540 -2;11765 -1;11794 -1;11828 -1;11889 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01712 B08832.0;07448 B08832.17;07791 B08832.18;07851 B08832.9;08115 B08832.10;10941 B08832.19;11130 B08832.20;11211 B08832.11;11540 B08832.12;10941 B08832.21;11130 B08832.22;11211 B08832.13;11540 B08832.14;11765 B08832.23;11794 B08832.24;11828 B08832.15;11889 B08832.16"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01711 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-355935) 16777216, degreeTerms% "01711 1;01714 -1;07414 -1;07724 -1;07829 -1;08079 -1;10941 -1;11130 -1;11211 -1;11540 -1;10934 -1;11123 -1;11204 -1;11533 -1;11765 -1;11794 -1;11828 -1;11889 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01714 B08832.25;07414 B08832.26;07724 B08832.27;07829 B08832.3;08079 B08832.4;10934 B08832.28;11123 B08832.29;11204 B08832.7;11533 B08832.8;10941 B08832.19;11130 B08832.20;11211 B08832.11;11540 B08832.12;11765 B08832.23;11794 B08832.24;11828 B08832.15;11889 B08832.16"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-355935) 16777216, degreeTerms% "01711 1;01714 -1;07414 -1;07724 -1;07829 -1;08079 -1;10941 -1;11130 -1;11211 -1;11540 -1;10934 -1;11123 -1;11204 -1;11533 -1;11765 -1;11794 -1;11828 -1;11889 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07445 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-133044601628909658609240113865887585) 3464093583436479746717222888892530688, degreeTerms% "07445 1;07450 -1;17063 -1;17522 -1;19009 -1;20377 -1;20219 -1;20665 -1;23705 -1;23923 -1;24767 -2;25320 -2;26141 -2;28940 -2;29719 -2;29925 -2;33183 -2;33854 -2;30506 -1;35153 -1;30651 -1;35666 -1;35714 -1;35752 -1;35813 -1;35858 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07450 B08832.30;17063 B08832.31;17522 B08832.32;19009 B08832.33;20377 B08832.34;20219 B08832.35;20665 B08832.36;23705 B08832.37;23923 B08832.38;24767 B08832.39;25320 B08832.40;26141 B08832.41;28940 B08832.42;29719 B08832.43;29925 B08832.44;33183 B08832.45;33854 B08832.46;24767 B08832.47;25320 B08832.48;26141 B08832.49;28940 B08832.50;29719 B08832.51;29925 B08832.52;33183 B08832.53;33854 B08832.54;30506 B08832.55;35153 B08832.56;30651 B08832.57;35666 B08832.58;35714 B08832.59;35752 B08832.60;35813 B08832.61;35858 B08832.62"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07445 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-5355707) 67108864, degreeTerms% "07445 1;07449 -1;17077 -1;17522 -1;19016 -1;20377 -1;20230 -1;20665 -1;23718 -1;23923 -1;24792 -2;25320 -2;26157 -2;28940 -2;29740 -2;29925 -2;33207 -2;33854 -2;30516 -1;35153 -1;30656 -1;35666 -1;35723 -1;35752 -1;35822 -1;35858 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07449 B08832.30;17077 B08832.63;17522 B08832.32;19016 B08832.64;20377 B08832.34;20230 B08832.65;20665 B08832.36;23718 B08832.66;23923 B08832.38;24792 B08832.67;25320 B08832.40;26157 B08832.68;28940 B08832.42;29740 B08832.69;29925 B08832.44;33207 B08832.70;33854 B08832.46;24792 B08832.71;25320 B08832.48;26157 B08832.72;28940 B08832.50;29740 B08832.73;29925 B08832.52;33207 B08832.74;33854 B08832.54;30516 B08832.75;35153 B08832.56;30656 B08832.76;35666 B08832.58;35723 B08832.77;35752 B08832.60;35822 B08832.78;35858 B08832.62"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07445 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1338053246417253695019673870671) 20282409603651670423947251286016, degreeTerms% "07445 1;07448 -1;17676 -1;19009 -1;19016 -1;20377 -1;23618 -1;23705 -1;23718 -1;23923 -1;19219 -2;26141 -2;26157 -2;28940 -2;33096 -2;33183 -2;33207 -2;33854 -2;20891 -1;30651 -1;30656 -1;35666 -1;35772 -1;35813 -1;35822 -1;35858 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07448 B08832.30;17676 B08832.79;19009 B08832.33;19016 B08832.64;20377 B08832.34;23618 B08832.80;23705 B08832.37;23718 B08832.66;23923 B08832.38;19219 B08832.81;26141 B08832.41;26157 B08832.68;28940 B08832.42;33096 B08832.82;33183 B08832.45;33207 B08832.70;33854 B08832.46;19219 B08832.83;26141 B08832.49;26157 B08832.72;28940 B08832.50;33096 B08832.84;33183 B08832.53;33207 B08832.74;33854 B08832.54;20891 B08832.85;30651 B08832.57;30656 B08832.76;35666 B08832.58;35772 B08832.86;35813 B08832.61;35822 B08832.78;35858 B08832.62"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07445 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (916911465760634389509425464170474847) 13856374333745918986868891555570122752, degreeTerms% "07445 1;07447 -1;20005 -1;20219 -1;20230 -1;20665 -1;23618 -1;23705 -1;23718 -1;23923 -1;29662 -2;29719 -2;29740 -2;29925 -2;33096 -2;33183 -2;33207 -2;33854 -2;35682 -1;35714 -1;35723 -1;35752 -1;35772 -1;35813 -1;35822 -1;35858 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07447 B08832.30;20005 B08832.87;20219 B08832.35;20230 B08832.65;20665 B08832.36;23618 B08832.80;23705 B08832.37;23718 B08832.66;23923 B08832.38;29662 B08832.88;29719 B08832.43;29740 B08832.69;29925 B08832.44;33096 B08832.82;33183 B08832.45;33207 B08832.70;33854 B08832.46;29662 B08832.89;29719 B08832.51;29740 B08832.73;29925 B08832.52;33096 B08832.84;33183 B08832.53;33207 B08832.74;33854 B08832.54;35682 B08832.90;35714 B08832.59;35723 B08832.77;35752 B08832.60;35772 B08832.86;35813 B08832.61;35822 B08832.78;35858 B08832.62"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07445 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-304531120328467769176710747543787405) 13856374333745918986868891555570122752, degreeTerms% "07445 1;07446 -1;18835 -1;24767 -1;24792 -1;25320 -1;19219 -1;26141 -1;26157 -1;28940 -1;29662 -1;29719 -1;29740 -1;29925 -1;33096 -1;33183 -1;33207 -1;33854 -1;20818 -1;30506 -1;30516 -1;35153 -1;20891 -1;30651 -1;30656 -1;35666 -1;35682 -1;35714 -1;35723 -1;35752 -1;35772 -1;35813 -1;35822 -1;35858 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07446 B08832.91;18835 B08832.92;24767 B08832.39;24792 B08832.67;25320 B08832.40;19219 B08832.81;26141 B08832.41;26157 B08832.68;28940 B08832.42;29662 B08832.88;29719 B08832.43;29740 B08832.69;29925 B08832.44;33096 B08832.82;33183 B08832.45;33207 B08832.70;33854 B08832.46;20818 B08832.93;30506 B08832.55;30516 B08832.75;35153 B08832.56;20891 B08832.85;30651 B08832.57;30656 B08832.76;35666 B08832.58;35682 B08832.90;35714 B08832.59;35723 B08832.77;35752 B08832.60;35772 B08832.86;35813 B08832.61;35822 B08832.78;35858 B08832.62"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1474901) 67108864, degreeTerms% "07445 1;07446 -1;18835 -1;24767 -1;24792 -1;25320 -1;19219 -1;26141 -1;26157 -1;28940 -1;29662 -1;29719 -1;29740 -1;29925 -1;33096 -1;33183 -1;33207 -1;33854 -1;20818 -1;30506 -1;30516 -1;35153 -1;20891 -1;30651 -1;30656 -1;35666 -1;35682 -1;35714 -1;35723 -1;35752 -1;35772 -1;35813 -1;35822 -1;35858 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01727 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-439121) 67108864, degreeTerms% "01727 1;01734 -1;04338 -1;04459 -1;07805 -1;08121 -1;07731 -1;08086 -1;11137 -1;11547 -1;07802 -1;08119 -1;11185 -1;11585 -1;11136 -1;11546 -1;11810 -1;11895 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01734 B08832.94;04338 B08832.95;04459 B08832.2;07731 B08832.27;08086 B08832.4;07802 B08832.96;08119 B08832.6;11136 B08832.29;11546 B08832.8;07805 B08832.18;08121 B08832.10;11137 B08832.20;11547 B08832.12;11185 B08832.22;11585 B08832.14;11810 B08832.24;11895 B08832.16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-439121) 67108864, degreeTerms% "01727 1;01734 -1;04338 -1;04459 -1;07805 -1;08121 -1;07731 -1;08086 -1;11137 -1;11547 -1;07802 -1;08119 -1;11185 -1;11585 -1;11136 -1;11546 -1;11810 -1;11895 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01727 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-96317) 8388608, degreeTerms% "01727 1;01728 -1;07455 -1;07805 -2;08121 -1;10937 -1;11137 -2;11547 -1;10964 -1;11185 -2;11585 -1;11767 -1;11810 -2;11895 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01728 B08832.0;07455 B08832.17;07805 B08832.18;07805 B08832.9;08121 B08832.10;10937 B08832.97;11137 B08832.20;11137 B08832.11;11547 B08832.12;10964 B08832.21;11185 B08832.22;11185 B08832.13;11585 B08832.14;11767 B08832.98;11810 B08832.24;11810 B08832.15;11895 B08832.16"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01727 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (975) 1048576, degreeTerms% "01727 1;01731 -1;07421 -1;07731 -2;08086 -1;10937 -1;11137 -2;11547 -1;10936 -1;11136 -2;11546 -1;11767 -1;11810 -2;11895 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01731 B08832.0;07421 B08832.26;07731 B08832.27;07731 B08832.3;08086 B08832.4;10936 B08832.99;11136 B08832.29;11136 B08832.7;11546 B08832.8;10937 B08832.97;11137 B08832.20;11137 B08832.11;11547 B08832.12;11767 B08832.98;11810 B08832.24;11810 B08832.15;11895 B08832.16"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01727 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-34271) 33554432, degreeTerms% "01727 1;01729 -1;07452 -1;07802 -2;08119 -1;10964 -1;11185 -2;11585 -1;10936 -1;11136 -2;11546 -1;11767 -1;11810 -2;11895 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01729 B08832.0;07452 B08832.100;07802 B08832.96;07802 B08832.5;08119 B08832.6;10936 B08832.99;11136 B08832.29;11136 B08832.7;11546 B08832.8;10964 B08832.21;11185 B08832.22;11185 B08832.13;11585 B08832.14;11767 B08832.98;11810 B08832.24;11810 B08832.15;11895 B08832.16"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07451 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-12295301094589135140777488166923089) 659827349225996142231851978836672512, degreeTerms% "07451 1;07456 -1;17066 -1;17523 -1;19011 -1;20378 -1;20221 -1;20666 -1;23707 -1;23924 -1;24769 -1;25321 -1;26143 -1;28941 -1;29721 -1;29926 -1;33185 -1;33855 -1;24783 -1;25327 -1;26150 -1;28947 -1;29729 -1;29932 -1;33194 -1;33862 -1;30505 -1;35154 -1;30650 -1;35667 -1;35716 -1;35753 -1;35815 -1;35859 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07456 B08832.101;17066 B08832.31;17523 B08832.32;19011 B08832.33;20378 B08832.34;20221 B08832.35;20666 B08832.36;23707 B08832.37;23924 B08832.38;24769 B08832.39;25321 B08832.40;26143 B08832.41;28941 B08832.42;29721 B08832.43;29926 B08832.44;33185 B08832.45;33855 B08832.46;24783 B08832.47;25327 B08832.48;26150 B08832.49;28947 B08832.50;29729 B08832.51;29932 B08832.52;33194 B08832.53;33862 B08832.54;30505 B08832.55;35154 B08832.56;30650 B08832.57;35667 B08832.58;35716 B08832.59;35753 B08832.60;35815 B08832.61;35859 B08832.62"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08832
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08848

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07451 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-312629) 16777216, degreeTerms% "07451 1;07456 -1;17066 -1;17523 -1;19011 -1;20378 -1;20221 -1;20666 -1;23707 -1;23924 -1;24769 -1;25321 -1;26143 -1;28941 -1;29721 -1;29926 -1;33185 -1;33855 -1;24783 -1;25327 -1;26150 -1;28947 -1;29729 -1;29932 -1;33194 -1;33862 -1;30505 -1;35154 -1;30650 -1;35667 -1;35716 -1;35753 -1;35815 -1;35859 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07456 B08832.101;17066 B08832.31;17523 B08832.32;19011 B08832.33;20378 B08832.34;20221 B08832.35;20666 B08832.36;23707 B08832.37;23924 B08832.38;24769 B08832.39;25321 B08832.40;26143 B08832.41;28941 B08832.42;29721 B08832.43;29926 B08832.44;33185 B08832.45;33855 B08832.46;24783 B08832.47;25327 B08832.48;26150 B08832.49;28947 B08832.50;29729 B08832.51;29932 B08832.52;33194 B08832.53;33862 B08832.54;30505 B08832.55;35154 B08832.56;30650 B08832.57;35667 B08832.58;35716 B08832.59;35753 B08832.60;35815 B08832.61;35859 B08832.62"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07451 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (71649930399741623337451818187) 20282409603651670423947251286016, degreeTerms% "07451 1;07455 -1;17677 -1;19011 -2;20378 -1;23619 -1;23707 -2;23924 -1;19217 -1;26143 -2;28941 -1;33097 -1;33185 -2;33855 -1;19224 -1;26150 -2;28947 -1;33104 -1;33194 -2;33862 -1;20890 -1;30650 -2;35667 -1;35772 -1;35815 -2;35859 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07455 B08832.30;17677 B08832.79;19011 B08832.33;19011 B08832.64;20378 B08832.34;23619 B08832.80;23707 B08832.37;23707 B08832.66;23924 B08832.38;19217 B08832.81;26143 B08832.41;26143 B08832.68;28941 B08832.42;33097 B08832.82;33185 B08832.45;33185 B08832.70;33855 B08832.46;19224 B08832.83;26150 B08832.49;26150 B08832.72;28947 B08832.50;33104 B08832.84;33194 B08832.53;33194 B08832.74;33862 B08832.54;20890 B08832.85;30650 B08832.57;30650 B08832.76;35667 B08832.58;35772 B08832.102;35815 B08832.61;35815 B08832.78;35859 B08832.62"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07451 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-24620646641631636364329726854411401) 659827349225996142231851978836672512, degreeTerms% "07451 1;07454 -1;20006 -1;20221 -2;20666 -1;23619 -1;23707 -2;23924 -1;29663 -1;29721 -2;29926 -1;33097 -1;33185 -2;33855 -1;29670 -1;29729 -2;29932 -1;33104 -1;33194 -2;33862 -1;35682 -1;35716 -2;35753 -1;35772 -1;35815 -2;35859 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07454 B08832.30;20006 B08832.87;20221 B08832.35;20221 B08832.65;20666 B08832.36;23619 B08832.80;23707 B08832.37;23707 B08832.66;23924 B08832.38;29663 B08832.88;29721 B08832.43;29721 B08832.69;29926 B08832.44;33097 B08832.82;33185 B08832.45;33185 B08832.70;33855 B08832.46;29670 B08832.89;29729 B08832.51;29729 B08832.73;29932 B08832.52;33104 B08832.84;33194 B08832.53;33194 B08832.74;33862 B08832.54;35682 B08832.103;35716 B08832.59;35716 B08832.77;35753 B08832.60;35772 B08832.102;35815 B08832.61;35815 B08832.78;35859 B08832.62"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07451 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (1114513) 16777216, degreeTerms% "07451 1;07453 -1;18830 -1;24769 -2;25321 -1;19217 -1;26143 -2;28941 -1;29663 -1;29721 -2;29926 -1;33097 -1;33185 -2;33855 -1;20816 -1;30505 -2;35154 -1;20890 -1;30650 -2;35667 -1;35682 -1;35716 -2;35753 -1;35772 -1;35815 -2;35859 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07453 B08832.30;18830 B08832.92;24769 B08832.39;24769 B08832.67;25321 B08832.40;19217 B08832.81;26143 B08832.41;26143 B08832.68;28941 B08832.42;29663 B08832.88;29721 B08832.43;29721 B08832.69;29926 B08832.44;33097 B08832.82;33185 B08832.45;33185 B08832.70;33855 B08832.46;20816 B08832.93;30505 B08832.55;30505 B08832.75;35154 B08832.56;20890 B08832.85;30650 B08832.57;30650 B08832.76;35667 B08832.58;35682 B08832.103;35716 B08832.59;35716 B08832.77;35753 B08832.60;35772 B08832.102;35815 B08832.61;35815 B08832.78;35859 B08832.62"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07451 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3794645) 67108864, degreeTerms% "07451 1;07452 -1;18841 -1;24783 -2;25327 -1;19224 -1;26150 -2;28947 -1;29670 -1;29729 -2;29932 -1;33104 -1;33194 -2;33862 -1;20816 -1;30505 -2;35154 -1;20890 -1;30650 -2;35667 -1;35682 -1;35716 -2;35753 -1;35772 -1;35815 -2;35859 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07452 B08832.30;18841 B08832.104;24783 B08832.47;24783 B08832.71;25327 B08832.48;19224 B08832.83;26150 B08832.49;26150 B08832.72;28947 B08832.50;29670 B08832.89;29729 B08832.51;29729 B08832.73;29932 B08832.52;33104 B08832.84;33194 B08832.53;33194 B08832.74;33862 B08832.54;20816 B08832.93;30505 B08832.55;30505 B08832.75;35154 B08832.56;20890 B08832.85;30650 B08832.57;30650 B08832.76;35667 B08832.58;35682 B08832.103;35716 B08832.59;35716 B08832.77;35753 B08832.60;35772 B08832.102;35815 B08832.61;35815 B08832.78;35859 B08832.62"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01739 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (800243) 67108864, degreeTerms% "01739 1;01746 -1;04344 -1;04463 -1;07812 -1;08125 -1;07737 -1;08095 -2;11151 -1;11558 -2;07795 -1;11178 -1;11143 -1;11552 -1;11816 -1;11900 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01746 B08832.105;04344 B08832.95;04463 B08832.2;07737 B08832.27;08095 B08832.4;07795 B08832.96;08095 B08832.106;11143 B08832.29;11552 B08832.8;07812 B08832.18;08125 B08832.10;11151 B08832.20;11558 B08832.12;11178 B08832.22;11558 B08832.107;11816 B08832.24;11900 B08832.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01739 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (800243) 67108864, degreeTerms% "01739 1;01746 -1;04344 -1;04463 -1;07812 -1;08125 -1;07795 -1;08095 -2;11178 -1;11558 -2;07737 -1;11151 -1;11143 -1;11552 -1;11816 -1;11900 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01746 B08832.105;04344 B08832.95;04463 B08832.2;07737 B08832.27;08095 B08832.4;07795 B08832.96;08095 B08832.106;11143 B08832.29;11552 B08832.8;07812 B08832.18;08125 B08832.10;11151 B08832.20;11558 B08832.12;11178 B08832.22;11558 B08832.107;11816 B08832.24;11900 B08832.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01739 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-828345) 8388608, degreeTerms% "01739 1;01740 -1;07460 -1;07812 -2;08125 -1;10951 -2;11151 -2;11178 -2;11558 -2;11770 -1;11816 -2;11900 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01740 B08832.0;07460 B08832.17;07812 B08832.18;07812 B08832.108;08125 B08832.10;10951 B08832.19;11151 B08832.20;11178 B08832.11;11558 B08832.12;10951 B08832.109;11178 B08832.22;11151 B08832.13;11558 B08832.107;11770 B08832.23;11816 B08832.24;11816 B08832.110;11900 B08832.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01739 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-841073) 33554432, degreeTerms% "01739 1;01742 -1;07426 -1;07737 -1;07795 -1;08095 -1;10951 -1;11151 -1;11178 -1;11558 -1;10947 -1;11143 -2;11552 -1;11770 -1;11816 -2;11900 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01742 B08832.105;07426 B08832.26;07737 B08832.27;07795 B08832.3;08095 B08832.4;10947 B08832.28;11143 B08832.29;11143 B08832.111;11552 B08832.8;10951 B08832.19;11151 B08832.20;11178 B08832.11;11558 B08832.12;11770 B08832.23;11816 B08832.24;11816 B08832.110;11900 B08832.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01739 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-841073) 33554432, degreeTerms% "01739 1;01742 -1;07426 -1;07795 -1;07737 -1;08095 -1;10951 -1;11178 -1;11151 -1;11558 -1;10947 -1;11143 -2;11552 -1;11770 -1;11816 -2;11900 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01742 B08832.105;07426 B08832.26;07737 B08832.27;07795 B08832.3;08095 B08832.4;10947 B08832.28;11143 B08832.29;11143 B08832.111;11552 B08832.8;10951 B08832.19;11151 B08832.20;11178 B08832.11;11558 B08832.12;11770 B08832.23;11816 B08832.24;11816 B08832.110;11900 B08832.16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07457 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1762905297843525031455902187253) 35494216806390423241907689750528, degreeTerms% "07457 1;07461 -1;17067 -1;17524 -1;19012 -1;20379 -1;20222 -1;20667 -1;23708 -1;23925 -1;24770 -1;25323 -2;26145 -1;28942 -2;29722 -1;29927 -2;33186 -1;33856 -2;24782 -1;26148 -1;29728 -1;33193 -1;30508 -1;35155 -1;30653 -1;35668 -1;35717 -1;35754 -1;35816 -1;35860 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07461 B08832.112;17067 B08832.31;17524 B08832.32;19012 B08832.33;20379 B08832.34;20222 B08832.35;20667 B08832.36;23708 B08832.37;23925 B08832.38;24770 B08832.39;25323 B08832.40;26145 B08832.41;28942 B08832.42;29722 B08832.43;29927 B08832.44;33186 B08832.45;33856 B08832.46;24782 B08832.47;25323 B08832.113;26148 B08832.49;28942 B08832.114;29728 B08832.51;29927 B08832.115;33193 B08832.53;33856 B08832.116;30508 B08832.55;35155 B08832.56;30653 B08832.57;35668 B08832.58;35717 B08832.59;35754 B08832.60;35816 B08832.61;35860 B08832.62"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07457 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3333121) 67108864, degreeTerms% "07457 1;07461 -1;17067 -1;17524 -1;19012 -1;20379 -1;20222 -1;20667 -1;23708 -1;23925 -1;24782 -1;25323 -2;26148 -1;28942 -2;29728 -1;29927 -2;33193 -1;33856 -2;24770 -1;26145 -1;29722 -1;33186 -1;30508 -1;35155 -1;30653 -1;35668 -1;35717 -1;35754 -1;35816 -1;35860 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07461 B08832.112;17067 B08832.31;17524 B08832.32;19012 B08832.33;20379 B08832.34;20222 B08832.35;20667 B08832.36;23708 B08832.37;23925 B08832.38;24770 B08832.39;25323 B08832.40;26145 B08832.41;28942 B08832.42;29722 B08832.43;29927 B08832.44;33186 B08832.45;33856 B08832.46;24782 B08832.47;25323 B08832.113;26148 B08832.49;28942 B08832.114;29728 B08832.51;29927 B08832.115;33193 B08832.53;33856 B08832.116;30508 B08832.55;35155 B08832.56;30653 B08832.57;35668 B08832.58;35717 B08832.59;35754 B08832.60;35816 B08832.61;35860 B08832.62"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07457 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-120851082359262741298620752901) 20282409603651670423947251286016, degreeTerms% "07457 1;07460 -1;17678 -1;19012 -2;20379 -1;23620 -1;23708 -2;23925 -1;19220 -2;26145 -2;26148 -2;28942 -2;33098 -2;33186 -2;33193 -2;33856 -2;20892 -1;30653 -2;35668 -1;35773 -1;35816 -2;35860 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07460 B08832.30;17678 B08832.79;19012 B08832.33;19012 B08832.117;20379 B08832.34;23620 B08832.80;23708 B08832.37;23708 B08832.118;23925 B08832.38;19220 B08832.81;26145 B08832.41;26148 B08832.68;28942 B08832.42;33098 B08832.82;33186 B08832.45;33193 B08832.70;33856 B08832.46;19220 B08832.119;26148 B08832.49;26145 B08832.72;28942 B08832.114;33098 B08832.120;33193 B08832.53;33186 B08832.74;33856 B08832.116;20892 B08832.85;30653 B08832.57;30653 B08832.121;35668 B08832.58;35773 B08832.86;35816 B08832.61;35816 B08832.122;35860 B08832.62"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07457 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3321674940984489607654264615703) 141976867225561692967630759002112, degreeTerms% "07457 1;07459 -1;20007 -1;20222 -2;20667 -1;23620 -1;23708 -2;23925 -1;29665 -2;29722 -2;29728 -2;29927 -2;33098 -2;33186 -2;33193 -2;33856 -2;35683 -1;35717 -2;35754 -1;35773 -1;35816 -2;35860 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07459 B08832.30;20007 B08832.87;20222 B08832.35;20222 B08832.123;20667 B08832.36;23620 B08832.80;23708 B08832.37;23708 B08832.118;23925 B08832.38;29665 B08832.88;29722 B08832.43;29728 B08832.69;29927 B08832.44;33098 B08832.82;33186 B08832.45;33193 B08832.70;33856 B08832.46;29665 B08832.124;29728 B08832.51;29722 B08832.73;29927 B08832.115;33098 B08832.120;33193 B08832.53;33186 B08832.74;33856 B08832.116;35683 B08832.90;35717 B08832.59;35717 B08832.125;35754 B08832.60;35773 B08832.86;35816 B08832.61;35816 B08832.122;35860 B08832.62"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07457 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (44239610901864986866889061901) 5070602400912917605986812821504, degreeTerms% "07457 1;07458 -1;18836 -1;24770 -1;24782 -1;25323 -1;19220 -1;26145 -1;26148 -1;28942 -1;29665 -1;29722 -1;29728 -1;29927 -1;33098 -1;33186 -1;33193 -1;33856 -1;20819 -1;30508 -2;35155 -1;20892 -1;30653 -2;35668 -1;35683 -1;35717 -2;35754 -1;35773 -1;35816 -2;35860 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07458 B08832.112;18836 B08832.92;24770 B08832.39;24782 B08832.67;25323 B08832.40;19220 B08832.81;26145 B08832.41;26148 B08832.68;28942 B08832.42;29665 B08832.88;29722 B08832.43;29728 B08832.69;29927 B08832.44;33098 B08832.82;33186 B08832.45;33193 B08832.70;33856 B08832.46;20819 B08832.93;30508 B08832.55;30508 B08832.126;35155 B08832.56;20892 B08832.85;30653 B08832.57;30653 B08832.121;35668 B08832.58;35683 B08832.90;35717 B08832.59;35717 B08832.125;35754 B08832.60;35773 B08832.86;35816 B08832.61;35816 B08832.122;35860 B08832.62"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07457 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (146377) 16777216, degreeTerms% "07457 1;07458 -1;18836 -1;24782 -1;24770 -1;25323 -1;19220 -1;26148 -1;26145 -1;28942 -1;29665 -1;29728 -1;29722 -1;29927 -1;33098 -1;33193 -1;33186 -1;33856 -1;20819 -1;30508 -2;35155 -1;20892 -1;30653 -2;35668 -1;35683 -1;35717 -2;35754 -1;35773 -1;35816 -2;35860 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07458 B08832.112;18836 B08832.92;24770 B08832.39;24782 B08832.67;25323 B08832.40;19220 B08832.81;26145 B08832.41;26148 B08832.68;28942 B08832.42;29665 B08832.88;29722 B08832.43;29728 B08832.69;29927 B08832.44;33098 B08832.82;33186 B08832.45;33193 B08832.70;33856 B08832.46;20819 B08832.93;30508 B08832.55;30508 B08832.126;35155 B08832.56;20892 B08832.85;30653 B08832.57;30653 B08832.121;35668 B08832.58;35683 B08832.90;35717 B08832.59;35717 B08832.125;35754 B08832.60;35773 B08832.86;35816 B08832.61;35816 B08832.122;35860 B08832.62"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows08848
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08864

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07462 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1276943988625270215799404406371725) 15333501660360662840504121972228096, degreeTerms% "07462 1;07468 -1;17068 -1;17525 -1;19005 -1;20381 -1;20223 -1;20668 -1;23710 -1;23927 -1;24771 -1;25324 -1;26134 -1;28944 -1;29725 -1;29930 -1;33190 -1;33860 -1;24784 -1;25328 -1;26135 -1;28949 -1;29732 -1;29935 -1;33198 -1;33866 -1;30499 -1;35158 -1;30645 -1;35669 -1;35718 -1;35755 -1;35817 -1;35861 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07468 B08832.30;17068 B08832.31;17525 B08832.32;19005 B08832.33;20381 B08832.34;20223 B08832.35;20668 B08832.36;23710 B08832.37;23927 B08832.38;24771 B08832.39;25324 B08832.40;26134 B08832.41;28944 B08832.42;29725 B08832.43;29930 B08832.44;33190 B08832.45;33860 B08832.46;24784 B08832.47;25328 B08832.48;26135 B08832.49;28949 B08832.50;29732 B08832.51;29935 B08832.52;33198 B08832.53;33866 B08832.54;30499 B08832.55;35158 B08832.56;30645 B08832.57;35669 B08832.58;35718 B08832.59;35755 B08832.60;35817 B08832.61;35861 B08832.62"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07462 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2035) 32768, degreeTerms% "07462 1;07467 -1;17078 -1;17525 -1;19007 -1;20381 -1;20231 -1;20668 -1;23720 -1;23927 -1;24793 -1;25324 -1;26137 -1;28944 -1;29743 -1;29930 -1;33211 -1;33860 -1;24796 -1;25328 -1;26139 -1;28949 -1;29747 -1;29935 -1;33216 -1;33866 -1;30501 -1;35158 -1;30646 -1;35669 -1;35724 -1;35755 -1;35823 -1;35861 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07467 B08832.30;17078 B08832.63;17525 B08832.32;19007 B08832.64;20381 B08832.34;20231 B08832.65;20668 B08832.36;23720 B08832.66;23927 B08832.38;24793 B08832.67;25324 B08832.40;26137 B08832.68;28944 B08832.42;29743 B08832.69;29930 B08832.44;33211 B08832.70;33860 B08832.46;24796 B08832.71;25328 B08832.48;26139 B08832.72;28949 B08832.50;29747 B08832.73;29935 B08832.52;33216 B08832.74;33866 B08832.54;30501 B08832.75;35158 B08832.56;30646 B08832.76;35669 B08832.58;35724 B08832.77;35755 B08832.60;35823 B08832.78;35861 B08832.62"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07462 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (663060650211167519961956844018623) 15333501660360662840504121972228096, degreeTerms% "07462 1;07466 -1;17674 -1;19005 -1;19007 -1;20381 -1;23621 -1;23710 -1;23720 -1;23927 -1;19213 -1;26134 -1;26137 -1;28944 -1;33102 -1;33190 -1;33211 -1;33860 -1;19215 -1;26135 -1;26139 -1;28949 -1;33108 -1;33198 -1;33216 -1;33866 -1;20888 -1;30645 -1;30646 -1;35669 -1;35764 -1;35817 -1;35823 -1;35861 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07466 B08832.30;17674 B08832.79;19005 B08832.33;19007 B08832.64;20381 B08832.34;23621 B08832.80;23710 B08832.37;23720 B08832.66;23927 B08832.38;19213 B08832.81;26134 B08832.41;26137 B08832.68;28944 B08832.42;33102 B08832.82;33190 B08832.45;33211 B08832.70;33860 B08832.46;19215 B08832.83;26135 B08832.49;26139 B08832.72;28949 B08832.50;33108 B08832.84;33198 B08832.53;33216 B08832.74;33866 B08832.54;20888 B08832.85;30645 B08832.57;30646 B08832.76;35669 B08832.58;35764 B08832.102;35817 B08832.61;35823 B08832.78;35861 B08832.62"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07462 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-4532281) 33554432, degreeTerms% "07462 1;07465 -1;20008 -1;20223 -1;20231 -1;20668 -1;23621 -1;23710 -1;23720 -1;23927 -1;29667 -1;29725 -1;29743 -1;29930 -1;33102 -1;33190 -1;33211 -1;33860 -1;29672 -1;29732 -1;29747 -1;29935 -1;33108 -1;33198 -1;33216 -1;33866 -1;35674 -1;35718 -1;35724 -1;35755 -1;35764 -1;35817 -1;35823 -1;35861 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07465 B08832.30;20008 B08832.87;20223 B08832.35;20231 B08832.65;20668 B08832.36;23621 B08832.80;23710 B08832.37;23720 B08832.66;23927 B08832.38;29667 B08832.88;29725 B08832.43;29743 B08832.69;29930 B08832.44;33102 B08832.82;33190 B08832.45;33211 B08832.70;33860 B08832.46;29672 B08832.89;29732 B08832.51;29747 B08832.73;29935 B08832.52;33108 B08832.84;33198 B08832.53;33216 B08832.74;33866 B08832.54;35674 B08832.103;35718 B08832.59;35724 B08832.77;35755 B08832.60;35764 B08832.102;35817 B08832.61;35823 B08832.78;35861 B08832.62"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07462 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (904778197571770092092597243272963) 7666750830180331420252060986114048, degreeTerms% "07462 1;07464 -1;18834 -1;24771 -1;24793 -1;25324 -1;19213 -1;26134 -1;26137 -1;28944 -1;29667 -1;29725 -1;29743 -1;29930 -1;33102 -1;33190 -1;33211 -1;33860 -1;20813 -1;30499 -1;30501 -1;35158 -1;20888 -1;30645 -1;30646 -1;35669 -1;35674 -1;35718 -1;35724 -1;35755 -1;35764 -1;35817 -1;35823 -1;35861 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07464 B08832.30;18834 B08832.92;24771 B08832.39;24793 B08832.67;25324 B08832.40;19213 B08832.81;26134 B08832.41;26137 B08832.68;28944 B08832.42;29667 B08832.88;29725 B08832.43;29743 B08832.69;29930 B08832.44;33102 B08832.82;33190 B08832.45;33211 B08832.70;33860 B08832.46;20813 B08832.93;30499 B08832.55;30501 B08832.75;35158 B08832.56;20888 B08832.85;30645 B08832.57;30646 B08832.76;35669 B08832.58;35674 B08832.103;35718 B08832.59;35724 B08832.77;35755 B08832.60;35764 B08832.102;35817 B08832.61;35823 B08832.78;35861 B08832.62"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07462 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (14243433) 67108864, degreeTerms% "07462 1;07463 -1;18839 -1;24784 -1;24796 -1;25328 -1;19215 -1;26135 -1;26139 -1;28949 -1;29672 -1;29732 -1;29747 -1;29935 -1;33108 -1;33198 -1;33216 -1;33866 -1;20813 -1;30499 -1;30501 -1;35158 -1;20888 -1;30645 -1;30646 -1;35669 -1;35674 -1;35718 -1;35724 -1;35755 -1;35764 -1;35817 -1;35823 -1;35861 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07463 B08832.30;18839 B08832.104;24784 B08832.47;24796 B08832.71;25328 B08832.48;19215 B08832.83;26135 B08832.49;26139 B08832.72;28949 B08832.50;29672 B08832.89;29732 B08832.51;29747 B08832.73;29935 B08832.52;33108 B08832.84;33198 B08832.53;33216 B08832.74;33866 B08832.54;20813 B08832.93;30499 B08832.55;30501 B08832.75;35158 B08832.56;20888 B08832.85;30645 B08832.57;30646 B08832.76;35669 B08832.58;35674 B08832.103;35718 B08832.59;35724 B08832.77;35755 B08832.60;35764 B08832.102;35817 B08832.61;35823 B08832.78;35861 B08832.62"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07469 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-575915886206089145883194014207) 5070602400912917605986812821504, degreeTerms% "07469 1;07473 -1;17079 -1;17526 -1;19004 -1;20384 -1;20233 -1;20669 -1;23725 -1;23930 -1;24798 -2;25330 -2;26133 -2;28954 -2;29753 -2;29941 -2;33226 -2;33876 -2;30498 -1;35162 -1;30644 -1;35670 -1;35725 -1;35756 -1;35824 -1;35862 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07473 B08832.101;17079 B08832.31;17526 B08832.32;19004 B08832.33;20384 B08832.34;20233 B08832.35;20669 B08832.36;23725 B08832.37;23930 B08832.38;24798 B08832.39;25330 B08832.40;26133 B08832.41;28954 B08832.42;29753 B08832.43;29941 B08832.44;33226 B08832.45;33876 B08832.46;24798 B08832.47;25330 B08832.48;26133 B08832.49;28954 B08832.50;29753 B08832.51;29941 B08832.52;33226 B08832.53;33876 B08832.54;30498 B08832.55;35162 B08832.56;30644 B08832.57;35670 B08832.58;35725 B08832.59;35756 B08832.60;35824 B08832.61;35862 B08832.62"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-952773) 8388608, degreeTerms% "07469 1;07473 -1;17079 -1;17526 -1;19004 -1;20384 -1;20233 -1;20669 -1;23725 -1;23930 -1;24798 -2;25330 -2;26133 -2;28954 -2;29753 -2;29941 -2;33226 -2;33876 -2;30498 -1;35162 -1;30644 -1;35670 -1;35725 -1;35756 -1;35824 -1;35862 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07469 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-367189254625491146893993738745570009) 12144133315005644969679264602004652032, degreeTerms% "07469 1;07472 -1;17672 -1;19004 -2;20384 -1;23623 -1;23725 -2;23930 -1;19212 -2;26133 -4;28954 -2;33118 -2;33226 -4;33876 -2;20887 -1;30644 -2;35670 -1;35761 -1;35824 -2;35862 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07472 B08832.30;17672 B08832.79;19004 B08832.33;19004 B08832.64;20384 B08832.34;23623 B08832.80;23725 B08832.37;23725 B08832.66;23930 B08832.38;19212 B08832.81;26133 B08832.41;26133 B08832.68;28954 B08832.42;33118 B08832.82;33226 B08832.45;33226 B08832.70;33876 B08832.46;19212 B08832.83;26133 B08832.49;26133 B08832.72;28954 B08832.50;33118 B08832.84;33226 B08832.53;33226 B08832.74;33876 B08832.54;20887 B08832.85;30644 B08832.57;30644 B08832.76;35670 B08832.58;35761 B08832.102;35824 B08832.61;35824 B08832.78;35862 B08832.62"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07469 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1289957) 33554432, degreeTerms% "07469 1;07471 -1;20010 -1;20233 -2;20669 -1;23623 -1;23725 -2;23930 -1;29675 -2;29753 -4;29941 -2;33118 -2;33226 -4;33876 -2;35671 -1;35725 -2;35756 -1;35761 -1;35824 -2;35862 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07471 B08832.30;20010 B08832.87;20233 B08832.35;20233 B08832.65;20669 B08832.36;23623 B08832.80;23725 B08832.37;23725 B08832.66;23930 B08832.38;29675 B08832.88;29753 B08832.43;29753 B08832.69;29941 B08832.44;33118 B08832.82;33226 B08832.45;33226 B08832.70;33876 B08832.46;29675 B08832.89;29753 B08832.51;29753 B08832.73;29941 B08832.52;33118 B08832.84;33226 B08832.53;33226 B08832.74;33876 B08832.54;35671 B08832.103;35725 B08832.59;35725 B08832.77;35756 B08832.60;35761 B08832.102;35824 B08832.61;35824 B08832.78;35862 B08832.62"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07469 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-7121779) 67108864, degreeTerms% "07469 1;07470 -1;18837 -1;24798 -2;25330 -1;19212 -1;26133 -2;28954 -1;29675 -1;29753 -2;29941 -1;33118 -1;33226 -2;33876 -1;20812 -1;30498 -2;35162 -1;20887 -1;30644 -2;35670 -1;35671 -1;35725 -2;35756 -1;35761 -1;35824 -2;35862 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07470 B08832.91;18837 B08832.127;24798 B08832.39;24798 B08832.67;25330 B08832.40;19212 B08832.81;26133 B08832.41;26133 B08832.68;28954 B08832.42;29675 B08832.88;29753 B08832.43;29753 B08832.69;29941 B08832.44;33118 B08832.82;33226 B08832.45;33226 B08832.70;33876 B08832.46;20812 B08832.93;30498 B08832.55;30498 B08832.75;35162 B08832.56;20887 B08832.85;30644 B08832.57;30644 B08832.76;35670 B08832.58;35671 B08832.103;35725 B08832.59;35725 B08832.77;35756 B08832.60;35761 B08832.102;35824 B08832.61;35824 B08832.78;35862 B08832.62"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-7121779) 67108864, degreeTerms% "07469 1;07470 -1;18837 -1;24798 -2;25330 -1;19212 -1;26133 -2;28954 -1;29675 -1;29753 -2;29941 -1;33118 -1;33226 -2;33876 -1;20812 -1;30498 -2;35162 -1;20887 -1;30644 -2;35670 -1;35671 -1;35725 -2;35756 -1;35761 -1;35824 -2;35862 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01752 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-102133) 16777216, degreeTerms% "01752 1;01756 -1;04374 -1;04467 -1;07870 -1;08139 -1;07868 -2;08138 -2;11258 -2;11608 -2;11257 -1;11607 -1;11833 -1;11905 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01756 B08832.128;04374 B08832.129;04467 B08832.130;07868 B08832.131;08138 B08832.132;07868 B08832.133;08138 B08832.134;11257 B08832.135;11607 B08832.136;07870 B08832.137;08139 B08832.138;11258 B08832.139;11608 B08832.140;11258 B08832.141;11608 B08832.142;11833 B08832.143;11905 B08832.144"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-102133) 16777216, degreeTerms% "01752 1;01756 -1;04374 -1;04467 -1;07870 -1;08139 -1;07868 -2;08138 -2;11258 -2;11608 -2;11257 -1;11607 -1;11833 -1;11905 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01752 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-208883) 8388608, degreeTerms% "01752 1;01753 -1;07477 -1;07870 -2;08139 -1;10973 -2;11258 -4;11608 -2;11773 -1;11833 -2;11905 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01753 B08832.145;07477 B08832.146;07870 B08832.137;07870 B08832.147;08139 B08832.138;10973 B08832.148;11258 B08832.139;11258 B08832.149;11608 B08832.140;10973 B08832.150;11258 B08832.141;11258 B08832.151;11608 B08832.142;11773 B08832.152;11833 B08832.143;11833 B08832.153;11905 B08832.144"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01752 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-378619) 67108864, degreeTerms% "01752 1;01754 -1;07475 -1;07868 -2;08138 -1;10973 -1;11258 -2;11608 -1;10972 -1;11257 -2;11607 -1;11773 -1;11833 -2;11905 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01754 B08832.154;07475 B08832.155;07868 B08832.131;07868 B08832.156;08138 B08832.132;10972 B08832.157;11257 B08832.135;11257 B08832.158;11607 B08832.136;10973 B08832.148;11258 B08832.139;11258 B08832.149;11608 B08832.140;11773 B08832.152;11833 B08832.143;11833 B08832.153;11905 B08832.144"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08864
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08880

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01752 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-378619) 67108864, degreeTerms% "01752 1;01754 -1;07475 -1;07868 -2;08138 -1;10973 -1;11258 -2;11608 -1;10972 -1;11257 -2;11607 -1;11773 -1;11833 -2;11905 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01754 B08832.154;07475 B08832.155;07868 B08832.131;07868 B08832.156;08138 B08832.132;10972 B08832.157;11257 B08832.135;11257 B08832.158;11607 B08832.136;10973 B08832.148;11258 B08832.139;11258 B08832.149;11608 B08832.140;11773 B08832.152;11833 B08832.143;11833 B08832.153;11905 B08832.144"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07474 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-157869) 33554432, degreeTerms% "07474 1;07478 -1;17080 -1;17527 -1;19492 -1;20385 -1;20236 -1;20671 -1;23728 -1;23932 -1;24801 -2;25333 -2;26690 -2;28957 -2;29754 -2;29942 -2;33227 -2;33877 -2;34863 -1;35163 -1;35640 -1;35863 -1;35936 -1;35983 -1;36070 -1;36125 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07478 B08832.159;17080 B08832.160;17527 B08832.161;19492 B08832.162;20385 B08832.163;20236 B08832.164;20671 B08832.165;23728 B08832.166;23932 B08832.167;24801 B08832.168;25333 B08832.169;26690 B08832.170;28957 B08832.171;29754 B08832.172;29942 B08832.173;33227 B08832.174;33877 B08832.175;24801 B08832.176;25333 B08832.177;26690 B08832.178;28957 B08832.179;29754 B08832.180;29942 B08832.181;33227 B08832.182;33877 B08832.183;34863 B08832.184;35163 B08832.185;35640 B08832.186;35863 B08832.187;35936 B08832.188;35983 B08832.189;36070 B08832.190;36125 B08832.191"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-157869) 33554432, degreeTerms% "07474 1;07478 -1;17080 -1;17527 -1;19492 -1;20385 -1;20236 -1;20671 -1;23728 -1;23932 -1;24801 -2;25333 -2;26690 -2;28957 -2;29754 -2;29942 -2;33227 -2;33877 -2;34863 -1;35163 -1;35640 -1;35863 -1;35936 -1;35983 -1;36070 -1;36125 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07474 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-191873) 16777216, degreeTerms% "07474 1;07477 -1;17761 -1;19492 -2;20385 -1;23627 -1;23728 -2;23932 -1;22839 -2;26690 -4;28957 -2;33119 -2;33227 -4;33877 -2;30658 -1;35640 -2;35863 -1;36018 -1;36070 -2;36125 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07477 B08832.192;17761 B08832.193;19492 B08832.162;19492 B08832.194;20385 B08832.163;23627 B08832.195;23728 B08832.166;23728 B08832.196;23932 B08832.167;22839 B08832.197;26690 B08832.170;26690 B08832.198;28957 B08832.171;33119 B08832.199;33227 B08832.174;33227 B08832.200;33877 B08832.175;22839 B08832.201;26690 B08832.178;26690 B08832.202;28957 B08832.179;33119 B08832.203;33227 B08832.182;33227 B08832.204;33877 B08832.183;30658 B08832.205;35640 B08832.186;35640 B08832.206;35863 B08832.187;36018 B08832.207;36070 B08832.190;36070 B08832.208;36125 B08832.191"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07474 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (88489) 67108864, degreeTerms% "07474 1;07476 -1;20013 -1;20236 -2;20671 -1;23627 -1;23728 -2;23932 -1;29677 -2;29754 -4;29942 -2;33119 -2;33227 -4;33877 -2;35894 -1;35936 -2;35983 -1;36018 -1;36070 -2;36125 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07476 B08832.192;20013 B08832.209;20236 B08832.164;20236 B08832.210;20671 B08832.165;23627 B08832.195;23728 B08832.166;23728 B08832.196;23932 B08832.167;29677 B08832.211;29754 B08832.172;29754 B08832.212;29942 B08832.173;33119 B08832.199;33227 B08832.174;33227 B08832.200;33877 B08832.175;29677 B08832.213;29754 B08832.180;29754 B08832.214;29942 B08832.181;33119 B08832.203;33227 B08832.182;33227 B08832.204;33877 B08832.183;35894 B08832.215;35936 B08832.188;35936 B08832.216;35983 B08832.189;36018 B08832.207;36070 B08832.190;36070 B08832.208;36125 B08832.191"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07474 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (316915) 67108864, degreeTerms% "07474 1;07475 -1;22496 -1;24801 -2;25333 -1;22839 -1;26690 -2;28957 -1;29677 -1;29754 -2;29942 -1;33119 -1;33227 -2;33877 -1;30323 -1;34863 -2;35163 -1;30658 -1;35640 -2;35863 -1;35894 -1;35936 -2;35983 -1;36018 -1;36070 -2;36125 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07475 B08832.217;22496 B08832.218;24801 B08832.168;24801 B08832.219;25333 B08832.169;22839 B08832.197;26690 B08832.170;26690 B08832.198;28957 B08832.171;29677 B08832.211;29754 B08832.172;29754 B08832.212;29942 B08832.173;33119 B08832.199;33227 B08832.174;33227 B08832.200;33877 B08832.175;30323 B08832.220;34863 B08832.184;34863 B08832.221;35163 B08832.185;30658 B08832.205;35640 B08832.186;35640 B08832.206;35863 B08832.187;35894 B08832.215;35936 B08832.188;35936 B08832.216;35983 B08832.189;36018 B08832.207;36070 B08832.190;36070 B08832.208;36125 B08832.191"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (316915) 67108864, degreeTerms% "07474 1;07475 -1;22496 -1;24801 -2;25333 -1;22839 -1;26690 -2;28957 -1;29677 -1;29754 -2;29942 -1;33119 -1;33227 -2;33877 -1;30323 -1;34863 -2;35163 -1;30658 -1;35640 -2;35863 -1;35894 -1;35936 -2;35983 -1;36018 -1;36070 -2;36125 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01763 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-97041) 8388608, degreeTerms% "01763 1;01772 -1;04380 -1;04471 -1;07876 -1;08144 -1;07887 -2;08149 -2;11271 -2;11620 -2;11276 -1;11625 -1;11843 -1;11914 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01772 B08832.145;04380 B08832.129;04471 B08832.222;07876 B08832.131;08144 B08832.132;07887 B08832.133;08149 B08832.134;11271 B08832.135;11620 B08832.136;07887 B08832.137;08149 B08832.223;11271 B08832.139;11620 B08832.140;11276 B08832.141;11625 B08832.142;11843 B08832.143;11914 B08832.144"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01763 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-91439) 8388608, degreeTerms% "01763 1;01768 -1;04391 -1;04471 -1;07895 -1;08144 -1;07900 -2;08149 -2;11284 -2;11620 -2;11289 -1;11625 -1;11849 -1;11914 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01768 B08832.145;04391 B08832.224;04471 B08832.222;07895 B08832.156;08144 B08832.132;07900 B08832.225;08149 B08832.134;11284 B08832.158;11620 B08832.136;07900 B08832.147;08149 B08832.223;11284 B08832.149;11620 B08832.140;11289 B08832.151;11625 B08832.142;11849 B08832.153;11914 B08832.144"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01763 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-100537) 67108864, degreeTerms% "01763 1;01765 -1;07482 -1;07876 -1;07895 -1;08144 -1;10979 -2;11271 -2;11284 -2;11620 -2;11778 -1;11843 -1;11849 -1;11914 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01765 B08832.145;07482 B08832.155;07876 B08832.131;07895 B08832.156;08144 B08832.132;10979 B08832.157;11271 B08832.135;11284 B08832.158;11620 B08832.136;10979 B08832.148;11271 B08832.139;11284 B08832.149;11620 B08832.140;11778 B08832.152;11843 B08832.143;11849 B08832.153;11914 B08832.144"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01763 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (8853) 1048576, degreeTerms% "01763 1;01764 -1;07487 -1;07887 -1;07900 -1;08149 -1;10979 -1;11271 -1;11284 -1;11620 -1;10984 -1;11276 -1;11289 -1;11625 -1;11778 -1;11843 -1;11849 -1;11914 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01764 B08832.226;07487 B08832.227;07887 B08832.133;07900 B08832.225;08149 B08832.134;10979 B08832.157;11271 B08832.135;11284 B08832.158;11620 B08832.136;10984 B08832.150;11276 B08832.141;11289 B08832.151;11625 B08832.142;11778 B08832.152;11843 B08832.143;11849 B08832.153;11914 B08832.144"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (8853) 1048576, degreeTerms% "01763 1;01764 -1;07487 -1;07887 -1;07900 -1;08149 -1;10979 -1;11271 -1;11284 -1;11620 -1;10984 -1;11276 -1;11289 -1;11625 -1;11778 -1;11843 -1;11849 -1;11914 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07479 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (82221) 16777216, degreeTerms% "07479 1;07484 -1;17081 -1;17528 -1;19470 -1;20386 -1;20237 -1;20672 -1;23729 -1;23933 -1;24802 -2;25334 -2;26656 -2;28958 -2;29756 -2;29944 -2;33229 -2;33879 -2;34865 -1;35165 -1;35642 -1;35865 -1;35937 -1;35984 -1;36071 -1;36126 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07484 B08832.192;17081 B08832.160;17528 B08832.161;19470 B08832.162;20386 B08832.163;20237 B08832.164;20672 B08832.165;23729 B08832.166;23933 B08832.167;24802 B08832.168;25334 B08832.169;26656 B08832.170;28958 B08832.171;29756 B08832.172;29944 B08832.173;33229 B08832.174;33879 B08832.175;24802 B08832.176;25334 B08832.177;26656 B08832.178;28958 B08832.179;29756 B08832.180;29944 B08832.181;33229 B08832.182;33879 B08832.183;34865 B08832.184;35165 B08832.185;35642 B08832.186;35865 B08832.187;35937 B08832.188;35984 B08832.189;36071 B08832.190;36126 B08832.191"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07479 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-532827) 33554432, degreeTerms% "07479 1;07483 -1;17084 -1;17528 -1;19477 -1;20386 -1;20240 -1;20672 -1;23732 -1;23933 -1;24806 -2;25334 -2;26666 -2;28958 -2;29759 -2;29944 -2;33232 -2;33879 -2;34867 -1;35165 -1;35644 -1;35865 -1;35939 -1;35984 -1;36073 -1;36126 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07483 B08832.192;17084 B08832.228;17528 B08832.161;19477 B08832.194;20386 B08832.163;20240 B08832.210;20672 B08832.165;23732 B08832.196;23933 B08832.167;24806 B08832.219;25334 B08832.169;26666 B08832.198;28958 B08832.171;29759 B08832.212;29944 B08832.173;33232 B08832.200;33879 B08832.175;24806 B08832.229;25334 B08832.177;26666 B08832.202;28958 B08832.179;29759 B08832.214;29944 B08832.181;33232 B08832.204;33879 B08832.183;34867 B08832.221;35165 B08832.185;35644 B08832.206;35865 B08832.187;35939 B08832.216;35984 B08832.189;36073 B08832.208;36126 B08832.191"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07479 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-56427) 8388608, degreeTerms% "07479 1;07482 -1;17754 -1;19470 -1;19477 -1;20386 -1;23628 -1;23729 -1;23732 -1;23933 -1;22816 -2;26656 -2;26666 -2;28958 -2;33120 -2;33229 -2;33232 -2;33879 -2;30638 -1;35642 -1;35644 -1;35865 -1;36019 -1;36071 -1;36073 -1;36126 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07482 B08832.192;17754 B08832.193;19470 B08832.162;19477 B08832.194;20386 B08832.163;23628 B08832.195;23729 B08832.166;23732 B08832.196;23933 B08832.167;22816 B08832.197;26656 B08832.170;26666 B08832.198;28958 B08832.171;33120 B08832.199;33229 B08832.174;33232 B08832.200;33879 B08832.175;22816 B08832.201;26656 B08832.178;26666 B08832.202;28958 B08832.179;33120 B08832.203;33229 B08832.182;33232 B08832.204;33879 B08832.183;30638 B08832.205;35642 B08832.186;35644 B08832.206;35865 B08832.187;36019 B08832.207;36071 B08832.190;36073 B08832.208;36126 B08832.191"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07479 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (125247) 67108864, degreeTerms% "07479 1;07481 -1;20014 -1;20237 -1;20240 -1;20672 -1;23628 -1;23729 -1;23732 -1;23933 -1;29678 -2;29756 -2;29759 -2;29944 -2;33120 -2;33229 -2;33232 -2;33879 -2;35895 -1;35937 -1;35939 -1;35984 -1;36019 -1;36071 -1;36073 -1;36126 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07481 B08832.192;20014 B08832.209;20237 B08832.164;20240 B08832.210;20672 B08832.165;23628 B08832.195;23729 B08832.166;23732 B08832.196;23933 B08832.167;29678 B08832.230;29756 B08832.172;29759 B08832.212;29944 B08832.173;33120 B08832.199;33229 B08832.174;33232 B08832.200;33879 B08832.175;29678 B08832.231;29756 B08832.180;29759 B08832.214;29944 B08832.181;33120 B08832.203;33229 B08832.182;33232 B08832.204;33879 B08832.183;35895 B08832.215;35937 B08832.188;35939 B08832.216;35984 B08832.189;36019 B08832.207;36071 B08832.190;36073 B08832.208;36126 B08832.191"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08880
end
