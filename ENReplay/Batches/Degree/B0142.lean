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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayDegreeMaskMoves.Rows09024
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956
public import ENReplay.Keys.P015
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows09088

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07627 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-407651) 67108864, degreeTerms% "07627 1;07630 -1;17135 -1;17553 -1;20166 -1;20502 -2;19952 -1;23803 -1;23983 -1;24931 -2;25451 -2;29137 -2;29413 -4;27965 -2;33440 -2;33975 -2;34961 -1;35219 -1;35909 -1;35960 -2;35726 -1;36319 -1;36370 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07630 B09024.94;17135 B09024.95;17553 B09024.96;19952 B09024.97;20502 B09024.98;20166 B09024.99;20502 B09024.100;23803 B09024.101;23983 B09024.102;24931 B09024.103;25451 B09024.104;27965 B09024.105;29413 B09024.106;29137 B09024.107;29413 B09024.108;33440 B09024.109;33975 B09024.110;24931 B09024.111;25451 B09024.112;27965 B09024.113;29413 B09024.114;29137 B09024.115;29413 B09024.116;33440 B09024.117;33975 B09024.118;34961 B09024.119;35219 B09024.120;35726 B09024.121;35960 B09024.122;35909 B09024.123;35960 B09024.124;36319 B09024.125;36370 B09024.126"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07627 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-959019) 67108864, degreeTerms% "07627 1;07629 -1;19453 -1;19952 -1;20166 -1;20502 -1;23666 -1;23803 -2;23983 -1;27813 -2;27965 -2;29137 -2;29413 -2;33336 -2;33440 -4;33975 -2;35684 -1;35726 -1;35909 -1;35960 -1;36267 -1;36319 -2;36370 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07629 B09024.94;19453 B09024.127;19952 B09024.97;20166 B09024.128;20502 B09024.98;23666 B09024.129;23803 B09024.101;23803 B09024.130;23983 B09024.102;27813 B09024.131;27965 B09024.105;29137 B09024.132;29413 B09024.106;33336 B09024.133;33440 B09024.109;33440 B09024.134;33975 B09024.110;27813 B09024.135;27965 B09024.113;29137 B09024.136;29413 B09024.114;33336 B09024.137;33440 B09024.117;33440 B09024.138;33975 B09024.118;35684 B09024.139;35726 B09024.121;35909 B09024.140;35960 B09024.122;36267 B09024.141;36319 B09024.125;36319 B09024.142;36370 B09024.126"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07627 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-959019) 67108864, degreeTerms% "07627 1;07629 -1;19453 -1;20166 -1;19952 -1;20502 -1;23666 -1;23803 -2;23983 -1;27813 -2;29137 -2;27965 -2;29413 -2;33336 -2;33440 -4;33975 -2;35684 -1;35909 -1;35726 -1;35960 -1;36267 -1;36319 -2;36370 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07629 B09024.94;19453 B09024.127;19952 B09024.97;20166 B09024.128;20502 B09024.98;23666 B09024.129;23803 B09024.101;23803 B09024.130;23983 B09024.102;27813 B09024.131;27965 B09024.105;29137 B09024.132;29413 B09024.106;33336 B09024.133;33440 B09024.109;33440 B09024.134;33975 B09024.110;27813 B09024.135;27965 B09024.113;29137 B09024.136;29413 B09024.114;33336 B09024.137;33440 B09024.117;33440 B09024.138;33975 B09024.118;35684 B09024.139;35726 B09024.121;35909 B09024.140;35960 B09024.122;36267 B09024.141;36319 B09024.125;36319 B09024.142;36370 B09024.126"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07627 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (286987) 67108864, degreeTerms% "07627 1;07628 -1;24648 -1;24931 -2;25451 -1;27813 -2;27965 -2;29137 -2;29413 -2;33336 -1;33440 -2;33975 -1;34905 -1;34961 -2;35219 -1;35684 -2;35726 -2;35909 -2;35960 -2;36267 -1;36319 -2;36370 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07628 B09024.143;24648 B09024.144;24931 B09024.103;24931 B09024.145;25451 B09024.104;27813 B09024.131;27965 B09024.105;29137 B09024.132;29413 B09024.106;27813 B09024.146;29137 B09024.107;27965 B09024.147;29413 B09024.108;33336 B09024.133;33440 B09024.109;33440 B09024.134;33975 B09024.110;34905 B09024.148;34961 B09024.119;34961 B09024.149;35219 B09024.120;35684 B09024.139;35726 B09024.121;35909 B09024.140;35960 B09024.122;35684 B09024.150;35909 B09024.123;35726 B09024.151;35960 B09024.124;36267 B09024.141;36319 B09024.125;36319 B09024.142;36370 B09024.126"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (286987) 67108864, degreeTerms% "07627 1;07628 -1;24648 -1;24931 -2;25451 -1;27813 -2;27965 -2;29137 -2;29413 -2;33336 -1;33440 -2;33975 -1;34905 -1;34961 -2;35219 -1;35684 -2;35726 -2;35909 -2;35960 -2;36267 -1;36319 -2;36370 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07631 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (648415) 33554432, degreeTerms% "07631 1;07636 -1;17136 -1;17554 -1;19953 -1;20504 -1;20167 -1;20506 -1;23804 -1;23985 -1;24933 -2;25453 -2;27968 -2;29416 -2;29141 -2;29418 -2;33442 -2;33977 -2;34963 -1;35221 -1;35728 -1;35962 -1;35913 -1;35965 -1;36320 -1;36371 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07636 B09024.152;17136 B09024.95;17554 B09024.96;19953 B09024.97;20504 B09024.98;20167 B09024.99;20506 B09024.100;23804 B09024.101;23985 B09024.102;24933 B09024.103;25453 B09024.104;27968 B09024.105;29416 B09024.106;29141 B09024.107;29418 B09024.108;33442 B09024.109;33977 B09024.110;24933 B09024.111;25453 B09024.112;27968 B09024.113;29416 B09024.114;29141 B09024.115;29418 B09024.116;33442 B09024.117;33977 B09024.118;34963 B09024.119;35221 B09024.120;35728 B09024.121;35962 B09024.122;35913 B09024.123;35965 B09024.124;36320 B09024.125;36371 B09024.126"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07631 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-401071) 33554432, degreeTerms% "07631 1;07635 -1;17139 -1;17554 -1;20170 -1;20504 -1;19955 -1;20506 -1;23806 -1;23985 -1;24937 -2;25453 -2;29139 -2;29416 -2;27970 -2;29418 -2;33445 -2;33977 -2;34965 -1;35221 -1;35910 -1;35962 -1;35730 -1;35965 -1;36322 -1;36371 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07635 B09024.152;17139 B09024.153;17554 B09024.96;20170 B09024.128;20504 B09024.98;19955 B09024.154;20506 B09024.100;23806 B09024.130;23985 B09024.102;24937 B09024.145;25453 B09024.104;29139 B09024.132;29416 B09024.106;27970 B09024.147;29418 B09024.108;33445 B09024.134;33977 B09024.110;24937 B09024.155;25453 B09024.112;29139 B09024.136;29416 B09024.114;27970 B09024.156;29418 B09024.116;33445 B09024.138;33977 B09024.118;34965 B09024.149;35221 B09024.120;35910 B09024.140;35962 B09024.122;35730 B09024.151;35965 B09024.124;36322 B09024.142;36371 B09024.126"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07631 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (57547) 33554432, degreeTerms% "07631 1;07634 -1;19455 -1;19953 -1;20170 -1;20504 -1;23667 -1;23804 -1;23806 -1;23985 -1;27816 -2;27968 -2;29139 -2;29416 -2;33337 -2;33442 -2;33445 -2;33977 -2;35685 -1;35728 -1;35910 -1;35962 -1;36268 -1;36320 -1;36322 -1;36371 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07634 B09024.152;19455 B09024.127;19953 B09024.97;20170 B09024.128;20504 B09024.98;23667 B09024.129;23804 B09024.101;23806 B09024.130;23985 B09024.102;27816 B09024.131;27968 B09024.105;29139 B09024.132;29416 B09024.106;33337 B09024.133;33442 B09024.109;33445 B09024.134;33977 B09024.110;27816 B09024.135;27968 B09024.113;29139 B09024.136;29416 B09024.114;33337 B09024.137;33442 B09024.117;33445 B09024.138;33977 B09024.118;35685 B09024.139;35728 B09024.121;35910 B09024.140;35962 B09024.122;36268 B09024.141;36320 B09024.125;36322 B09024.142;36371 B09024.126"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07631 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-181699) 16777216, degreeTerms% "07631 1;07633 -1;19438 -1;20167 -1;19955 -1;20506 -1;23667 -1;23804 -1;23806 -1;23985 -1;27817 -2;29141 -2;27970 -2;29418 -2;33337 -2;33442 -2;33445 -2;33977 -2;35687 -1;35913 -1;35730 -1;35965 -1;36268 -1;36320 -1;36322 -1;36371 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07633 B09024.152;19438 B09024.157;20167 B09024.99;19955 B09024.154;20506 B09024.100;23667 B09024.129;23804 B09024.101;23806 B09024.130;23985 B09024.102;27817 B09024.146;29141 B09024.107;27970 B09024.147;29418 B09024.108;33337 B09024.133;33442 B09024.109;33445 B09024.134;33977 B09024.110;27817 B09024.158;29141 B09024.115;27970 B09024.156;29418 B09024.116;33337 B09024.137;33442 B09024.117;33445 B09024.138;33977 B09024.118;35687 B09024.150;35913 B09024.123;35730 B09024.151;35965 B09024.124;36268 B09024.141;36320 B09024.125;36322 B09024.142;36371 B09024.126"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07631 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-220513) 16777216, degreeTerms% "07631 1;07632 -1;24650 -1;24933 -1;24937 -1;25453 -1;27816 -1;27968 -1;29139 -1;29416 -1;27817 -1;29141 -1;27970 -1;29418 -1;33337 -1;33442 -1;33445 -1;33977 -1;34906 -1;34963 -1;34965 -1;35221 -1;35685 -1;35728 -1;35910 -1;35962 -1;35687 -1;35913 -1;35730 -1;35965 -1;36268 -1;36320 -1;36322 -1;36371 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07632 B09024.143;24650 B09024.144;24933 B09024.103;24937 B09024.145;25453 B09024.104;27816 B09024.131;27968 B09024.105;29139 B09024.132;29416 B09024.106;27817 B09024.146;29141 B09024.107;27970 B09024.147;29418 B09024.108;33337 B09024.133;33442 B09024.109;33445 B09024.134;33977 B09024.110;34906 B09024.148;34963 B09024.119;34965 B09024.149;35221 B09024.120;35685 B09024.139;35728 B09024.121;35910 B09024.140;35962 B09024.122;35687 B09024.150;35913 B09024.123;35730 B09024.151;35965 B09024.124;36268 B09024.141;36320 B09024.125;36322 B09024.142;36371 B09024.126"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-220513) 16777216, degreeTerms% "07631 1;07632 -1;24650 -1;24933 -1;24937 -1;25453 -1;27816 -1;27968 -1;29139 -1;29416 -1;27817 -1;29141 -1;27970 -1;29418 -1;33337 -1;33442 -1;33445 -1;33977 -1;34906 -1;34963 -1;34965 -1;35221 -1;35685 -1;35728 -1;35910 -1;35962 -1;35687 -1;35913 -1;35730 -1;35965 -1;36268 -1;36320 -1;36322 -1;36371 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07637 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-91747) 16777216, degreeTerms% "07637 1;07643 -1;17137 -1;17555 -1;19954 -1;20505 -1;20169 -1;20508 -1;23805 -1;23986 -1;24932 -1;25452 -1;27967 -1;29415 -1;29143 -1;29420 -1;33443 -1;33978 -1;24935 -1;25454 -1;27969 -1;29417 -1;29144 -1;29421 -1;33444 -1;33979 -1;34964 -1;35222 -1;35729 -1;35963 -1;35914 -1;35966 -1;36321 -1;36372 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07643 B09024.152;17137 B09024.95;17555 B09024.96;19954 B09024.97;20505 B09024.98;20169 B09024.99;20508 B09024.100;23805 B09024.101;23986 B09024.102;24932 B09024.103;25452 B09024.104;27967 B09024.105;29415 B09024.106;29143 B09024.107;29420 B09024.108;33443 B09024.109;33978 B09024.110;24935 B09024.111;25454 B09024.112;27969 B09024.113;29417 B09024.114;29144 B09024.115;29421 B09024.116;33444 B09024.117;33979 B09024.118;34964 B09024.119;35222 B09024.120;35729 B09024.121;35963 B09024.122;35914 B09024.123;35966 B09024.124;36321 B09024.125;36372 B09024.126"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07637 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-21731) 8388608, degreeTerms% "07637 1;07642 -1;17140 -1;17555 -1;20171 -1;20505 -1;19956 -1;20508 -1;23807 -1;23986 -1;24936 -1;25452 -1;29138 -1;29415 -1;27971 -1;29420 -1;33446 -1;33978 -1;24938 -1;25454 -1;29140 -1;29417 -1;27972 -1;29421 -1;33447 -1;33979 -1;34966 -1;35222 -1;35911 -1;35963 -1;35731 -1;35966 -1;36323 -1;36372 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07642 B09024.152;17140 B09024.153;17555 B09024.96;20171 B09024.128;20505 B09024.98;19956 B09024.154;20508 B09024.100;23807 B09024.130;23986 B09024.102;24936 B09024.145;25452 B09024.104;29138 B09024.132;29415 B09024.106;27971 B09024.147;29420 B09024.108;33446 B09024.134;33978 B09024.110;24938 B09024.155;25454 B09024.112;29140 B09024.136;29417 B09024.114;27972 B09024.156;29421 B09024.116;33447 B09024.138;33979 B09024.118;34966 B09024.149;35222 B09024.120;35911 B09024.140;35963 B09024.122;35731 B09024.151;35966 B09024.124;36323 B09024.142;36372 B09024.126"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07637 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-258185) 67108864, degreeTerms% "07637 1;07641 -1;19454 -1;19954 -1;20171 -1;20505 -1;23668 -1;23805 -1;23807 -1;23986 -1;27814 -1;27967 -1;29138 -1;29415 -1;33338 -1;33443 -1;33446 -1;33978 -1;27815 -1;27969 -1;29140 -1;29417 -1;33339 -1;33444 -1;33447 -1;33979 -1;35686 -1;35729 -1;35911 -1;35963 -1;36269 -1;36321 -1;36323 -1;36372 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07641 B09024.152;19454 B09024.127;19954 B09024.97;20171 B09024.128;20505 B09024.98;23668 B09024.129;23805 B09024.101;23807 B09024.130;23986 B09024.102;27814 B09024.131;27967 B09024.105;29138 B09024.132;29415 B09024.106;33338 B09024.133;33443 B09024.109;33446 B09024.134;33978 B09024.110;27815 B09024.135;27969 B09024.113;29140 B09024.136;29417 B09024.114;33339 B09024.137;33444 B09024.117;33447 B09024.138;33979 B09024.118;35686 B09024.139;35729 B09024.121;35911 B09024.140;35963 B09024.122;36269 B09024.141;36321 B09024.125;36323 B09024.142;36372 B09024.126"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07637 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (556689) 67108864, degreeTerms% "07637 1;07640 -1;19456 -1;20169 -1;19956 -1;20508 -1;23668 -1;23805 -1;23807 -1;23986 -1;27820 -1;29143 -1;27971 -1;29420 -1;33338 -1;33443 -1;33446 -1;33978 -1;27821 -1;29144 -1;27972 -1;29421 -1;33339 -1;33444 -1;33447 -1;33979 -1;35688 -1;35914 -1;35731 -1;35966 -1;36269 -1;36321 -1;36323 -1;36372 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07640 B09024.152;19456 B09024.157;20169 B09024.99;19956 B09024.154;20508 B09024.100;23668 B09024.129;23805 B09024.101;23807 B09024.130;23986 B09024.102;27820 B09024.146;29143 B09024.107;27971 B09024.147;29420 B09024.108;33338 B09024.133;33443 B09024.109;33446 B09024.134;33978 B09024.110;27821 B09024.158;29144 B09024.115;27972 B09024.156;29421 B09024.116;33339 B09024.137;33444 B09024.117;33447 B09024.138;33979 B09024.118;35688 B09024.150;35914 B09024.123;35731 B09024.151;35966 B09024.124;36269 B09024.141;36321 B09024.125;36323 B09024.142;36372 B09024.126"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07637 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (685933) 67108864, degreeTerms% "07637 1;07639 -1;24649 -1;24932 -1;24936 -1;25452 -1;27814 -1;27967 -1;29138 -1;29415 -1;27820 -1;29143 -1;27971 -1;29420 -1;33338 -1;33443 -1;33446 -1;33978 -1;34907 -1;34964 -1;34966 -1;35222 -1;35686 -1;35729 -1;35911 -1;35963 -1;35688 -1;35914 -1;35731 -1;35966 -1;36269 -1;36321 -1;36323 -1;36372 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07639 B09024.152;24649 B09024.144;24932 B09024.103;24936 B09024.145;25452 B09024.104;27814 B09024.131;27967 B09024.105;29138 B09024.132;29415 B09024.106;27820 B09024.146;29143 B09024.107;27971 B09024.147;29420 B09024.108;33338 B09024.133;33443 B09024.109;33446 B09024.134;33978 B09024.110;34907 B09024.148;34964 B09024.119;34966 B09024.149;35222 B09024.120;35686 B09024.139;35729 B09024.121;35911 B09024.140;35963 B09024.122;35688 B09024.150;35914 B09024.123;35731 B09024.151;35966 B09024.124;36269 B09024.141;36321 B09024.125;36323 B09024.142;36372 B09024.126"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09088
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09104

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07637 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (20905) 67108864, degreeTerms% "07637 1;07638 -1;24651 -1;24935 -1;24938 -1;25454 -1;27815 -1;27969 -1;29140 -1;29417 -1;27821 -1;29144 -1;27972 -1;29421 -1;33339 -1;33444 -1;33447 -1;33979 -1;34907 -1;34964 -1;34966 -1;35222 -1;35686 -1;35729 -1;35911 -1;35963 -1;35688 -1;35914 -1;35731 -1;35966 -1;36269 -1;36321 -1;36323 -1;36372 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07638 B09024.152;24651 B09024.159;24935 B09024.111;24938 B09024.155;25454 B09024.112;27815 B09024.135;27969 B09024.113;29140 B09024.136;29417 B09024.114;27821 B09024.158;29144 B09024.115;27972 B09024.156;29421 B09024.116;33339 B09024.137;33444 B09024.117;33447 B09024.138;33979 B09024.118;34907 B09024.148;34964 B09024.119;34966 B09024.149;35222 B09024.120;35686 B09024.139;35729 B09024.121;35911 B09024.140;35963 B09024.122;35688 B09024.150;35914 B09024.123;35731 B09024.151;35966 B09024.124;36269 B09024.141;36321 B09024.125;36323 B09024.142;36372 B09024.126"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07644 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-591569) 67108864, degreeTerms% "07644 1;07647 -1;17141 -1;17556 -1;19957 -1;20510 -2;20172 -1;23808 -1;23988 -1;24940 -2;25455 -2;27974 -2;29423 -4;29146 -2;33451 -2;33982 -2;34968 -1;35224 -1;35734 -1;35969 -2;35917 -1;36324 -1;36373 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07647 B09024.94;17141 B09024.95;17556 B09024.96;19957 B09024.97;20510 B09024.98;20172 B09024.99;20510 B09024.100;23808 B09024.101;23988 B09024.102;24940 B09024.103;25455 B09024.104;27974 B09024.105;29423 B09024.106;29146 B09024.107;29423 B09024.108;33451 B09024.109;33982 B09024.110;24940 B09024.111;25455 B09024.112;27974 B09024.113;29423 B09024.114;29146 B09024.115;29423 B09024.116;33451 B09024.117;33982 B09024.118;34968 B09024.119;35224 B09024.120;35734 B09024.121;35969 B09024.122;35917 B09024.123;35969 B09024.124;36324 B09024.125;36373 B09024.126"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07644 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-591569) 67108864, degreeTerms% "07644 1;07647 -1;17141 -1;17556 -1;20172 -1;20510 -2;19957 -1;23808 -1;23988 -1;24940 -2;25455 -2;29146 -2;29423 -4;27974 -2;33451 -2;33982 -2;34968 -1;35224 -1;35917 -1;35969 -2;35734 -1;36324 -1;36373 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07647 B09024.94;17141 B09024.95;17556 B09024.96;19957 B09024.97;20510 B09024.98;20172 B09024.99;20510 B09024.100;23808 B09024.101;23988 B09024.102;24940 B09024.103;25455 B09024.104;27974 B09024.105;29423 B09024.106;29146 B09024.107;29423 B09024.108;33451 B09024.109;33982 B09024.110;24940 B09024.111;25455 B09024.112;27974 B09024.113;29423 B09024.114;29146 B09024.115;29423 B09024.116;33451 B09024.117;33982 B09024.118;34968 B09024.119;35224 B09024.120;35734 B09024.121;35969 B09024.122;35917 B09024.123;35969 B09024.124;36324 B09024.125;36373 B09024.126"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07644 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-358281) 67108864, degreeTerms% "07644 1;07646 -1;19444 -1;19957 -1;20172 -1;20510 -1;23669 -1;23808 -2;23988 -1;27819 -2;27974 -2;29146 -2;29423 -2;33342 -2;33451 -4;33982 -2;35691 -1;35734 -1;35917 -1;35969 -1;36270 -1;36324 -2;36373 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07646 B09024.94;19444 B09024.127;19957 B09024.97;20172 B09024.128;20510 B09024.98;23669 B09024.129;23808 B09024.101;23808 B09024.130;23988 B09024.102;27819 B09024.131;27974 B09024.105;29146 B09024.132;29423 B09024.106;33342 B09024.133;33451 B09024.109;33451 B09024.134;33982 B09024.110;27819 B09024.135;27974 B09024.113;29146 B09024.136;29423 B09024.114;33342 B09024.137;33451 B09024.117;33451 B09024.138;33982 B09024.118;35691 B09024.139;35734 B09024.121;35917 B09024.140;35969 B09024.122;36270 B09024.141;36324 B09024.125;36324 B09024.142;36373 B09024.126"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07644 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-358281) 67108864, degreeTerms% "07644 1;07646 -1;19444 -1;20172 -1;19957 -1;20510 -1;23669 -1;23808 -2;23988 -1;27819 -2;29146 -2;27974 -2;29423 -2;33342 -2;33451 -4;33982 -2;35691 -1;35917 -1;35734 -1;35969 -1;36270 -1;36324 -2;36373 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07646 B09024.94;19444 B09024.127;19957 B09024.97;20172 B09024.128;20510 B09024.98;23669 B09024.129;23808 B09024.101;23808 B09024.130;23988 B09024.102;27819 B09024.131;27974 B09024.105;29146 B09024.132;29423 B09024.106;33342 B09024.133;33451 B09024.109;33451 B09024.134;33982 B09024.110;27819 B09024.135;27974 B09024.113;29146 B09024.136;29423 B09024.114;33342 B09024.137;33451 B09024.117;33451 B09024.138;33982 B09024.118;35691 B09024.139;35734 B09024.121;35917 B09024.140;35969 B09024.122;36270 B09024.141;36324 B09024.125;36324 B09024.142;36373 B09024.126"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07644 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (350841) 67108864, degreeTerms% "07644 1;07645 -1;24653 -1;24940 -2;25455 -1;27819 -2;27974 -2;29146 -2;29423 -2;33342 -1;33451 -2;33982 -1;34909 -1;34968 -2;35224 -1;35691 -2;35734 -2;35917 -2;35969 -2;36270 -1;36324 -2;36373 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07645 B09024.143;24653 B09024.144;24940 B09024.103;24940 B09024.145;25455 B09024.104;27819 B09024.131;27974 B09024.105;29146 B09024.132;29423 B09024.106;27819 B09024.146;29146 B09024.107;27974 B09024.147;29423 B09024.108;33342 B09024.133;33451 B09024.109;33451 B09024.134;33982 B09024.110;34909 B09024.148;34968 B09024.119;34968 B09024.149;35224 B09024.120;35691 B09024.139;35734 B09024.121;35917 B09024.140;35969 B09024.122;35691 B09024.150;35917 B09024.123;35734 B09024.151;35969 B09024.124;36270 B09024.141;36324 B09024.125;36324 B09024.142;36373 B09024.126"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (350841) 67108864, degreeTerms% "07644 1;07645 -1;24653 -1;24940 -2;25455 -1;27819 -2;27974 -2;29146 -2;29423 -2;33342 -1;33451 -2;33982 -1;34909 -1;34968 -2;35224 -1;35691 -2;35734 -2;35917 -2;35969 -2;36270 -1;36324 -2;36373 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07648 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (84619) 8388608, degreeTerms% "07648 1;07653 -1;17142 -1;17557 -1;19958 -1;20519 -1;20174 -1;20534 -1;23810 -1;23998 -1;24950 -2;25467 -2;27995 -2;29446 -2;29175 -2;29463 -2;33463 -2;33995 -2;34976 -1;35233 -1;35735 -1;35970 -1;35942 -1;35987 -1;36325 -1;36374 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07653 B09024.152;17142 B09024.95;17557 B09024.96;19958 B09024.97;20519 B09024.98;20174 B09024.99;20534 B09024.100;23810 B09024.101;23998 B09024.102;24950 B09024.103;25467 B09024.104;27995 B09024.105;29446 B09024.106;29175 B09024.107;29463 B09024.108;33463 B09024.109;33995 B09024.110;24950 B09024.111;25467 B09024.112;27995 B09024.113;29446 B09024.114;29175 B09024.115;29463 B09024.116;33463 B09024.117;33995 B09024.118;34976 B09024.119;35233 B09024.120;35735 B09024.121;35970 B09024.122;35942 B09024.123;35987 B09024.124;36325 B09024.125;36374 B09024.126"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07648 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-713001) 67108864, degreeTerms% "07648 1;07652 -1;17159 -1;17557 -1;20194 -1;20519 -1;19971 -1;20534 -1;23825 -1;23998 -1;24976 -2;25467 -2;29158 -2;29446 -2;28010 -2;29463 -2;33490 -2;33995 -2;34990 -1;35233 -1;35918 -1;35970 -1;35746 -1;35987 -1;36336 -1;36374 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07652 B09024.152;17159 B09024.153;17557 B09024.96;20194 B09024.128;20519 B09024.98;19971 B09024.154;20534 B09024.100;23825 B09024.130;23998 B09024.102;24976 B09024.145;25467 B09024.104;29158 B09024.132;29446 B09024.106;28010 B09024.147;29463 B09024.108;33490 B09024.134;33995 B09024.110;24976 B09024.155;25467 B09024.112;29158 B09024.136;29446 B09024.114;28010 B09024.156;29463 B09024.116;33490 B09024.138;33995 B09024.118;34990 B09024.149;35233 B09024.120;35918 B09024.140;35970 B09024.122;35746 B09024.151;35987 B09024.124;36336 B09024.142;36374 B09024.126"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07648 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3519271) 67108864, degreeTerms% "07648 1;07651 -1;19462 -1;19958 -1;20194 -1;20519 -1;23671 -1;23810 -1;23825 -1;23998 -1;27840 -2;27995 -2;29158 -2;29446 -2;33343 -2;33463 -2;33490 -2;33995 -2;35692 -1;35735 -1;35918 -1;35970 -1;36271 -1;36325 -1;36336 -1;36374 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07651 B09024.152;19462 B09024.127;19958 B09024.97;20194 B09024.128;20519 B09024.98;23671 B09024.129;23810 B09024.101;23825 B09024.130;23998 B09024.102;27840 B09024.131;27995 B09024.105;29158 B09024.132;29446 B09024.106;33343 B09024.133;33463 B09024.109;33490 B09024.134;33995 B09024.110;27840 B09024.135;27995 B09024.113;29158 B09024.136;29446 B09024.114;33343 B09024.137;33463 B09024.117;33490 B09024.138;33995 B09024.118;35692 B09024.139;35735 B09024.121;35918 B09024.140;35970 B09024.122;36271 B09024.141;36325 B09024.125;36336 B09024.142;36374 B09024.126"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07648 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-558041) 33554432, degreeTerms% "07648 1;07650 -1;19435 -1;20174 -1;19971 -1;20534 -1;23671 -1;23810 -1;23825 -1;23998 -1;27847 -2;29175 -2;28010 -2;29463 -2;33343 -2;33463 -2;33490 -2;33995 -2;35708 -1;35942 -1;35746 -1;35987 -1;36271 -1;36325 -1;36336 -1;36374 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07650 B09024.152;19435 B09024.157;20174 B09024.99;19971 B09024.154;20534 B09024.100;23671 B09024.129;23810 B09024.101;23825 B09024.130;23998 B09024.102;27847 B09024.146;29175 B09024.107;28010 B09024.147;29463 B09024.108;33343 B09024.133;33463 B09024.109;33490 B09024.134;33995 B09024.110;27847 B09024.158;29175 B09024.115;28010 B09024.156;29463 B09024.116;33343 B09024.137;33463 B09024.117;33490 B09024.138;33995 B09024.118;35708 B09024.150;35942 B09024.123;35746 B09024.151;35987 B09024.124;36271 B09024.141;36325 B09024.125;36336 B09024.142;36374 B09024.126"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07648 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (115959) 16777216, degreeTerms% "07648 1;07649 -1;24662 -1;24950 -1;24976 -1;25467 -1;27840 -1;27995 -1;29158 -1;29446 -1;27847 -1;29175 -1;28010 -1;29463 -1;33343 -1;33463 -1;33490 -1;33995 -1;34910 -1;34976 -1;34990 -1;35233 -1;35692 -1;35735 -1;35918 -1;35970 -1;35708 -1;35942 -1;35746 -1;35987 -1;36271 -1;36325 -1;36336 -1;36374 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07649 B09024.143;24662 B09024.144;24950 B09024.103;24976 B09024.145;25467 B09024.104;27840 B09024.131;27995 B09024.105;29158 B09024.132;29446 B09024.106;27847 B09024.146;29175 B09024.107;28010 B09024.147;29463 B09024.108;33343 B09024.133;33463 B09024.109;33490 B09024.134;33995 B09024.110;34910 B09024.148;34976 B09024.119;34990 B09024.149;35233 B09024.120;35692 B09024.139;35735 B09024.121;35918 B09024.140;35970 B09024.122;35708 B09024.150;35942 B09024.123;35746 B09024.151;35987 B09024.124;36271 B09024.141;36325 B09024.125;36336 B09024.142;36374 B09024.126"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (115959) 16777216, degreeTerms% "07648 1;07649 -1;24662 -1;24950 -1;24976 -1;25467 -1;27840 -1;27995 -1;29158 -1;29446 -1;27847 -1;29175 -1;28010 -1;29463 -1;33343 -1;33463 -1;33490 -1;33995 -1;34910 -1;34976 -1;34990 -1;35233 -1;35692 -1;35735 -1;35918 -1;35970 -1;35708 -1;35942 -1;35746 -1;35987 -1;36271 -1;36325 -1;36336 -1;36374 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07654 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (1862535) 67108864, degreeTerms% "07654 1;07660 -1;17143 -1;17558 -1;19960 -1;20520 -1;20176 -1;20536 -1;23812 -1;23999 -1;24942 -1;25459 -1;27987 -1;29437 -1;29177 -1;29465 -1;33464 -1;33996 -1;24952 -1;25468 -1;27996 -1;29447 -1;29178 -1;29466 -1;33465 -1;33997 -1;34977 -1;35234 -1;35736 -1;35971 -1;35943 -1;35988 -1;36326 -1;36375 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07660 B09024.152;17143 B09024.95;17558 B09024.96;19960 B09024.97;20520 B09024.98;20176 B09024.99;20536 B09024.100;23812 B09024.101;23999 B09024.102;24942 B09024.103;25459 B09024.104;27987 B09024.105;29437 B09024.106;29177 B09024.107;29465 B09024.108;33464 B09024.109;33996 B09024.110;24952 B09024.111;25468 B09024.112;27996 B09024.113;29447 B09024.114;29178 B09024.115;29466 B09024.116;33465 B09024.117;33997 B09024.118;34977 B09024.119;35234 B09024.120;35736 B09024.121;35971 B09024.122;35943 B09024.123;35988 B09024.124;36326 B09024.125;36375 B09024.126"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07654 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2718447) 67108864, degreeTerms% "07654 1;07659 -1;17160 -1;17558 -1;20195 -1;20520 -1;19972 -1;20536 -1;23826 -1;23999 -1;24972 -1;25459 -1;29149 -1;29437 -1;28011 -1;29465 -1;33491 -1;33996 -1;24977 -1;25468 -1;29159 -1;29447 -1;28012 -1;29466 -1;33492 -1;33997 -1;34991 -1;35234 -1;35919 -1;35971 -1;35747 -1;35988 -1;36337 -1;36375 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07659 B09024.152;17160 B09024.153;17558 B09024.96;20195 B09024.128;20520 B09024.98;19972 B09024.154;20536 B09024.100;23826 B09024.130;23999 B09024.102;24972 B09024.145;25459 B09024.104;29149 B09024.132;29437 B09024.106;28011 B09024.147;29465 B09024.108;33491 B09024.134;33996 B09024.110;24977 B09024.155;25468 B09024.112;29159 B09024.136;29447 B09024.114;28012 B09024.156;29466 B09024.116;33492 B09024.138;33997 B09024.118;34991 B09024.149;35234 B09024.120;35919 B09024.140;35971 B09024.122;35747 B09024.151;35988 B09024.124;36337 B09024.142;36375 B09024.126"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07654 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-682351) 33554432, degreeTerms% "07654 1;07658 -1;19459 -1;19960 -1;20195 -1;20520 -1;23672 -1;23812 -1;23826 -1;23999 -1;27825 -1;27987 -1;29149 -1;29437 -1;33344 -1;33464 -1;33491 -1;33996 -1;27833 -1;27996 -1;29159 -1;29447 -1;33345 -1;33465 -1;33492 -1;33997 -1;35693 -1;35736 -1;35919 -1;35971 -1;36272 -1;36326 -1;36337 -1;36375 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07658 B09024.152;19459 B09024.127;19960 B09024.97;20195 B09024.128;20520 B09024.98;23672 B09024.129;23812 B09024.101;23826 B09024.130;23999 B09024.102;27825 B09024.131;27987 B09024.105;29149 B09024.132;29437 B09024.106;33344 B09024.133;33464 B09024.109;33491 B09024.134;33996 B09024.110;27833 B09024.135;27996 B09024.113;29159 B09024.136;29447 B09024.114;33345 B09024.137;33465 B09024.117;33492 B09024.138;33997 B09024.118;35693 B09024.139;35736 B09024.121;35919 B09024.140;35971 B09024.122;36272 B09024.141;36326 B09024.125;36337 B09024.142;36375 B09024.126"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09104
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09120

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07654 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (38455) 67108864, degreeTerms% "07654 1;07657 -1;19441 -1;20176 -1;19972 -1;20536 -1;23672 -1;23812 -1;23826 -1;23999 -1;27850 -1;29177 -1;28011 -1;29465 -1;33344 -1;33464 -1;33491 -1;33996 -1;27851 -1;29178 -1;28012 -1;29466 -1;33345 -1;33465 -1;33492 -1;33997 -1;35709 -1;35943 -1;35747 -1;35988 -1;36272 -1;36326 -1;36337 -1;36375 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07657 B09024.152;19441 B09024.157;20176 B09024.99;19972 B09024.154;20536 B09024.100;23672 B09024.129;23812 B09024.101;23826 B09024.130;23999 B09024.102;27850 B09024.146;29177 B09024.107;28011 B09024.147;29465 B09024.108;33344 B09024.133;33464 B09024.109;33491 B09024.134;33996 B09024.110;27851 B09024.158;29178 B09024.115;28012 B09024.156;29466 B09024.116;33345 B09024.137;33465 B09024.117;33492 B09024.138;33997 B09024.118;35709 B09024.150;35943 B09024.123;35747 B09024.151;35988 B09024.124;36272 B09024.141;36326 B09024.125;36337 B09024.142;36375 B09024.126"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07654 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3128189) 67108864, degreeTerms% "07654 1;07656 -1;24655 -1;24942 -1;24972 -1;25459 -1;27825 -1;27987 -1;29149 -1;29437 -1;27850 -1;29177 -1;28011 -1;29465 -1;33344 -1;33464 -1;33491 -1;33996 -1;34911 -1;34977 -1;34991 -1;35234 -1;35693 -1;35736 -1;35919 -1;35971 -1;35709 -1;35943 -1;35747 -1;35988 -1;36272 -1;36326 -1;36337 -1;36375 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07656 B09024.152;24655 B09024.144;24942 B09024.103;24972 B09024.145;25459 B09024.104;27825 B09024.131;27987 B09024.105;29149 B09024.132;29437 B09024.106;27850 B09024.146;29177 B09024.107;28011 B09024.147;29465 B09024.108;33344 B09024.133;33464 B09024.109;33491 B09024.134;33996 B09024.110;34911 B09024.148;34977 B09024.119;34991 B09024.149;35234 B09024.120;35693 B09024.139;35736 B09024.121;35919 B09024.140;35971 B09024.122;35709 B09024.150;35943 B09024.123;35747 B09024.151;35988 B09024.124;36272 B09024.141;36326 B09024.125;36337 B09024.142;36375 B09024.126"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07654 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-204615) 4194304, degreeTerms% "07654 1;07655 -1;24663 -1;24952 -1;24977 -1;25468 -1;27833 -1;27996 -1;29159 -1;29447 -1;27851 -1;29178 -1;28012 -1;29466 -1;33345 -1;33465 -1;33492 -1;33997 -1;34911 -1;34977 -1;34991 -1;35234 -1;35693 -1;35736 -1;35919 -1;35971 -1;35709 -1;35943 -1;35747 -1;35988 -1;36272 -1;36326 -1;36337 -1;36375 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07655 B09024.152;24663 B09024.159;24952 B09024.111;24977 B09024.155;25468 B09024.112;27833 B09024.135;27996 B09024.113;29159 B09024.136;29447 B09024.114;27851 B09024.158;29178 B09024.115;28012 B09024.156;29466 B09024.116;33345 B09024.137;33465 B09024.117;33492 B09024.138;33997 B09024.118;34911 B09024.148;34977 B09024.119;34991 B09024.149;35234 B09024.120;35693 B09024.139;35736 B09024.121;35919 B09024.140;35971 B09024.122;35709 B09024.150;35943 B09024.123;35747 B09024.151;35988 B09024.124;36272 B09024.141;36326 B09024.125;36337 B09024.142;36375 B09024.126"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07661 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-486383) 67108864, degreeTerms% "07661 1;07664 -1;17145 -1;17559 -1;19961 -1;20521 -2;20177 -1;23813 -1;24000 -1;24954 -2;25469 -2;27997 -2;29448 -4;29160 -2;33466 -2;33998 -2;34978 -1;35235 -1;35737 -1;35973 -2;35921 -1;36327 -1;36376 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07664 B09024.94;17145 B09024.95;17559 B09024.96;19961 B09024.97;20521 B09024.98;20177 B09024.99;20521 B09024.100;23813 B09024.101;24000 B09024.102;24954 B09024.103;25469 B09024.104;27997 B09024.105;29448 B09024.106;29160 B09024.107;29448 B09024.108;33466 B09024.109;33998 B09024.110;24954 B09024.111;25469 B09024.112;27997 B09024.113;29448 B09024.114;29160 B09024.115;29448 B09024.116;33466 B09024.117;33998 B09024.118;34978 B09024.119;35235 B09024.120;35737 B09024.121;35973 B09024.122;35921 B09024.123;35973 B09024.124;36327 B09024.125;36376 B09024.126"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07661 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-486383) 67108864, degreeTerms% "07661 1;07664 -1;17145 -1;17559 -1;20177 -1;20521 -2;19961 -1;23813 -1;24000 -1;24954 -2;25469 -2;29160 -2;29448 -4;27997 -2;33466 -2;33998 -2;34978 -1;35235 -1;35921 -1;35973 -2;35737 -1;36327 -1;36376 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07664 B09024.94;17145 B09024.95;17559 B09024.96;19961 B09024.97;20521 B09024.98;20177 B09024.99;20521 B09024.100;23813 B09024.101;24000 B09024.102;24954 B09024.103;25469 B09024.104;27997 B09024.105;29448 B09024.106;29160 B09024.107;29448 B09024.108;33466 B09024.109;33998 B09024.110;24954 B09024.111;25469 B09024.112;27997 B09024.113;29448 B09024.114;29160 B09024.115;29448 B09024.116;33466 B09024.117;33998 B09024.118;34978 B09024.119;35235 B09024.120;35737 B09024.121;35973 B09024.122;35921 B09024.123;35973 B09024.124;36327 B09024.125;36376 B09024.126"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07661 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1701313) 67108864, degreeTerms% "07661 1;07663 -1;19440 -1;19961 -1;20177 -1;20521 -1;23673 -1;23813 -2;24000 -1;27841 -2;27997 -2;29160 -2;29448 -2;33346 -2;33466 -4;33998 -2;35694 -1;35737 -1;35921 -1;35973 -1;36273 -1;36327 -2;36376 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07663 B09024.94;19440 B09024.127;19961 B09024.97;20177 B09024.128;20521 B09024.98;23673 B09024.129;23813 B09024.101;23813 B09024.130;24000 B09024.102;27841 B09024.131;27997 B09024.105;29160 B09024.132;29448 B09024.106;33346 B09024.133;33466 B09024.109;33466 B09024.134;33998 B09024.110;27841 B09024.135;27997 B09024.113;29160 B09024.136;29448 B09024.114;33346 B09024.137;33466 B09024.117;33466 B09024.138;33998 B09024.118;35694 B09024.139;35737 B09024.121;35921 B09024.140;35973 B09024.122;36273 B09024.141;36327 B09024.125;36327 B09024.142;36376 B09024.126"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07661 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1701313) 67108864, degreeTerms% "07661 1;07663 -1;19440 -1;20177 -1;19961 -1;20521 -1;23673 -1;23813 -2;24000 -1;27841 -2;29160 -2;27997 -2;29448 -2;33346 -2;33466 -4;33998 -2;35694 -1;35921 -1;35737 -1;35973 -1;36273 -1;36327 -2;36376 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07663 B09024.94;19440 B09024.127;19961 B09024.97;20177 B09024.128;20521 B09024.98;23673 B09024.129;23813 B09024.101;23813 B09024.130;24000 B09024.102;27841 B09024.131;27997 B09024.105;29160 B09024.132;29448 B09024.106;33346 B09024.133;33466 B09024.109;33466 B09024.134;33998 B09024.110;27841 B09024.135;27997 B09024.113;29160 B09024.136;29448 B09024.114;33346 B09024.137;33466 B09024.117;33466 B09024.138;33998 B09024.118;35694 B09024.139;35737 B09024.121;35921 B09024.140;35973 B09024.122;36273 B09024.141;36327 B09024.125;36327 B09024.142;36376 B09024.126"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07661 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-405569) 8388608, degreeTerms% "07661 1;07662 -1;24664 -1;24954 -2;25469 -1;27841 -2;27997 -2;29160 -2;29448 -2;33346 -1;33466 -2;33998 -1;34912 -1;34978 -2;35235 -1;35694 -2;35737 -2;35921 -2;35973 -2;36273 -1;36327 -2;36376 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07662 B09024.143;24664 B09024.144;24954 B09024.103;24954 B09024.145;25469 B09024.104;27841 B09024.131;27997 B09024.105;29160 B09024.132;29448 B09024.106;27841 B09024.146;29160 B09024.107;27997 B09024.147;29448 B09024.108;33346 B09024.133;33466 B09024.109;33466 B09024.134;33998 B09024.110;34912 B09024.148;34978 B09024.119;34978 B09024.149;35235 B09024.120;35694 B09024.139;35737 B09024.121;35921 B09024.140;35973 B09024.122;35694 B09024.150;35921 B09024.123;35737 B09024.151;35973 B09024.124;36273 B09024.141;36327 B09024.125;36327 B09024.142;36376 B09024.126"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-405569) 8388608, degreeTerms% "07661 1;07662 -1;24664 -1;24954 -2;25469 -1;27841 -2;27997 -2;29160 -2;29448 -2;33346 -1;33466 -2;33998 -1;34912 -1;34978 -2;35235 -1;35694 -2;35737 -2;35921 -2;35973 -2;36273 -1;36327 -2;36376 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07665 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-615037) 67108864, degreeTerms% "07665 1;07671 -1;17146 -1;17560 -1;19962 -1;20523 -1;20178 -1;20528 -1;23814 -1;24001 -1;24953 -1;25461 -1;27998 -1;29450 -1;29151 -1;29439 -1;33467 -1;33999 -1;24955 -1;25470 -1;27999 -1;29451 -1;29168 -1;29456 -1;33468 -1;34000 -1;34979 -1;35236 -1;35738 -1;35974 -1;35929 -1;35979 -1;36328 -1;36377 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07671 B09024.152;17146 B09024.95;17560 B09024.96;19962 B09024.97;20523 B09024.98;20178 B09024.99;20528 B09024.100;23814 B09024.101;24001 B09024.102;24953 B09024.103;25461 B09024.160;27998 B09024.105;29450 B09024.106;29151 B09024.107;29439 B09024.108;33467 B09024.109;33999 B09024.110;24955 B09024.111;25470 B09024.112;27999 B09024.113;29451 B09024.114;29168 B09024.115;29456 B09024.116;33468 B09024.117;34000 B09024.118;34979 B09024.119;35236 B09024.120;35738 B09024.121;35974 B09024.122;35929 B09024.123;35979 B09024.124;36328 B09024.125;36377 B09024.126"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07665 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-831599) 67108864, degreeTerms% "07665 1;07670 -1;17151 -1;17560 -1;20189 -1;20523 -1;19967 -1;20528 -1;23820 -1;24001 -1;24946 -1;25461 -1;29162 -1;29450 -1;27989 -1;29439 -1;33475 -1;33999 -1;24967 -1;25470 -1;29163 -1;29451 -1;28004 -1;29456 -1;33483 -1;34000 -1;34984 -1;35236 -1;35922 -1;35974 -1;35742 -1;35979 -1;36332 -1;36377 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07670 B09024.152;17151 B09024.153;17560 B09024.96;20189 B09024.128;20523 B09024.98;19967 B09024.154;20528 B09024.100;23820 B09024.130;24001 B09024.102;24946 B09024.145;25461 B09024.160;29162 B09024.132;29450 B09024.106;27989 B09024.147;29439 B09024.108;33475 B09024.134;33999 B09024.110;24967 B09024.155;25470 B09024.112;29163 B09024.136;29451 B09024.114;28004 B09024.156;29456 B09024.116;33483 B09024.138;34000 B09024.118;34984 B09024.149;35236 B09024.120;35922 B09024.140;35974 B09024.122;35742 B09024.151;35979 B09024.124;36332 B09024.142;36377 B09024.126"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07665 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-7308917) 67108864, degreeTerms% "07665 1;07669 -1;19463 -1;19962 -1;20189 -1;20523 -1;23674 -1;23814 -1;23820 -1;24001 -1;27844 -1;27998 -1;29162 -1;29450 -1;33347 -1;33467 -1;33475 -1;33999 -1;27845 -1;27999 -1;29163 -1;29451 -1;33348 -1;33468 -1;33483 -1;34000 -1;35695 -1;35738 -1;35922 -1;35974 -1;36274 -1;36328 -1;36332 -1;36377 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07669 B09024.152;19463 B09024.127;19962 B09024.97;20189 B09024.128;20523 B09024.98;23674 B09024.129;23814 B09024.101;23820 B09024.130;24001 B09024.102;27844 B09024.131;27998 B09024.105;29162 B09024.132;29450 B09024.106;33347 B09024.133;33467 B09024.109;33475 B09024.134;33999 B09024.110;27845 B09024.135;27999 B09024.113;29163 B09024.136;29451 B09024.114;33348 B09024.137;33468 B09024.117;33483 B09024.138;34000 B09024.118;35695 B09024.139;35738 B09024.121;35922 B09024.140;35974 B09024.122;36274 B09024.141;36328 B09024.125;36332 B09024.142;36377 B09024.126"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07665 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-135191) 8388608, degreeTerms% "07665 1;07668 -1;19439 -1;20178 -1;19967 -1;20528 -1;23674 -1;23814 -1;23820 -1;24001 -1;27826 -1;29151 -1;27989 -1;29439 -1;33347 -1;33467 -1;33475 -1;33999 -1;27834 -1;29168 -1;28004 -1;29456 -1;33348 -1;33468 -1;33483 -1;34000 -1;35701 -1;35929 -1;35742 -1;35979 -1;36274 -1;36328 -1;36332 -1;36377 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07668 B09024.152;19439 B09024.157;20178 B09024.99;19967 B09024.154;20528 B09024.100;23674 B09024.129;23814 B09024.101;23820 B09024.130;24001 B09024.102;27826 B09024.146;29151 B09024.107;27989 B09024.147;29439 B09024.108;33347 B09024.133;33467 B09024.109;33475 B09024.134;33999 B09024.110;27834 B09024.158;29168 B09024.115;28004 B09024.156;29456 B09024.116;33348 B09024.137;33468 B09024.117;33483 B09024.138;34000 B09024.118;35701 B09024.150;35929 B09024.123;35742 B09024.151;35979 B09024.124;36274 B09024.141;36328 B09024.125;36332 B09024.142;36377 B09024.126"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07665 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1436003) 33554432, degreeTerms% "07665 1;07667 -1;24658 -1;24953 -1;24946 -1;25461 -1;27844 -1;27998 -1;29162 -1;29450 -1;27826 -1;29151 -1;27989 -1;29439 -1;33347 -1;33467 -1;33475 -1;33999 -1;34913 -1;34979 -1;34984 -1;35236 -1;35695 -1;35738 -1;35922 -1;35974 -1;35701 -1;35929 -1;35742 -1;35979 -1;36274 -1;36328 -1;36332 -1;36377 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07667 B09024.152;24658 B09024.161;24953 B09024.103;24946 B09024.145;25461 B09024.160;27844 B09024.131;27998 B09024.105;29162 B09024.132;29450 B09024.106;27826 B09024.146;29151 B09024.107;27989 B09024.147;29439 B09024.108;33347 B09024.133;33467 B09024.109;33475 B09024.134;33999 B09024.110;34913 B09024.148;34979 B09024.119;34984 B09024.149;35236 B09024.120;35695 B09024.139;35738 B09024.121;35922 B09024.140;35974 B09024.122;35701 B09024.150;35929 B09024.123;35742 B09024.151;35979 B09024.124;36274 B09024.141;36328 B09024.125;36332 B09024.142;36377 B09024.126"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07665 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3491351) 33554432, degreeTerms% "07665 1;07666 -1;24665 -1;24955 -1;24967 -1;25470 -1;27845 -1;27999 -1;29163 -1;29451 -1;27834 -1;29168 -1;28004 -1;29456 -1;33348 -1;33468 -1;33483 -1;34000 -1;34913 -1;34979 -1;34984 -1;35236 -1;35695 -1;35738 -1;35922 -1;35974 -1;35701 -1;35929 -1;35742 -1;35979 -1;36274 -1;36328 -1;36332 -1;36377 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07666 B09024.152;24665 B09024.159;24955 B09024.111;24967 B09024.155;25470 B09024.112;27845 B09024.135;27999 B09024.113;29163 B09024.136;29451 B09024.114;27834 B09024.158;29168 B09024.115;28004 B09024.156;29456 B09024.116;33348 B09024.137;33468 B09024.117;33483 B09024.138;34000 B09024.118;34913 B09024.148;34979 B09024.119;34984 B09024.149;35236 B09024.120;35695 B09024.139;35738 B09024.121;35922 B09024.140;35974 B09024.122;35701 B09024.150;35929 B09024.123;35742 B09024.151;35979 B09024.124;36274 B09024.141;36328 B09024.125;36332 B09024.142;36377 B09024.126"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07672 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-14779) 8388608, degreeTerms% "07672 1;07677 -1;17147 -1;17561 -1;19963 -1;20525 -1;20179 -1;20538 -1;23815 -1;24004 -1;24957 -2;25471 -2;28001 -2;29453 -2;29180 -2;29468 -2;33472 -2;34004 -2;34981 -1;35238 -1;35739 -1;35975 -1;35946 -1;35991 -1;36329 -1;36378 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07677 B09024.152;17147 B09024.95;17561 B09024.96;19963 B09024.97;20525 B09024.98;20179 B09024.99;20538 B09024.100;23815 B09024.101;24004 B09024.102;24957 B09024.103;25471 B09024.104;28001 B09024.105;29453 B09024.106;29180 B09024.107;29468 B09024.108;33472 B09024.109;34004 B09024.110;24957 B09024.111;25471 B09024.112;28001 B09024.113;29453 B09024.114;29180 B09024.115;29468 B09024.116;33472 B09024.117;34004 B09024.118;34981 B09024.119;35238 B09024.120;35739 B09024.121;35975 B09024.122;35946 B09024.123;35991 B09024.124;36329 B09024.125;36378 B09024.126"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09120
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09136

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07672 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (207677) 16777216, degreeTerms% "07672 1;07676 -1;17161 -1;17561 -1;20196 -1;20525 -1;19973 -1;20538 -1;23827 -1;24004 -1;24979 -2;25471 -2;29165 -2;29453 -2;28014 -2;29468 -2;33496 -2;34004 -2;34993 -1;35238 -1;35925 -1;35975 -1;35750 -1;35991 -1;36338 -1;36378 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07676 B09024.152;17161 B09024.153;17561 B09024.96;20196 B09024.128;20525 B09024.98;19973 B09024.154;20538 B09024.100;23827 B09024.130;24004 B09024.102;24979 B09024.145;25471 B09024.104;29165 B09024.132;29453 B09024.106;28014 B09024.147;29468 B09024.108;33496 B09024.134;34004 B09024.110;24979 B09024.155;25471 B09024.112;29165 B09024.136;29453 B09024.114;28014 B09024.156;29468 B09024.116;33496 B09024.138;34004 B09024.118;34993 B09024.149;35238 B09024.120;35925 B09024.140;35975 B09024.122;35750 B09024.151;35991 B09024.124;36338 B09024.142;36378 B09024.126"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07672 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (168501) 8388608, degreeTerms% "07672 1;07675 -1;19446 -1;19963 -1;20196 -1;20525 -1;23675 -1;23815 -1;23827 -1;24004 -1;27843 -2;28001 -2;29165 -2;29453 -2;33352 -2;33472 -2;33496 -2;34004 -2;35698 -1;35739 -1;35925 -1;35975 -1;36275 -1;36329 -1;36338 -1;36378 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07675 B09024.152;19446 B09024.127;19963 B09024.97;20196 B09024.128;20525 B09024.98;23675 B09024.129;23815 B09024.101;23827 B09024.130;24004 B09024.102;27843 B09024.131;28001 B09024.105;29165 B09024.132;29453 B09024.106;33352 B09024.133;33472 B09024.109;33496 B09024.134;34004 B09024.110;27843 B09024.135;28001 B09024.113;29165 B09024.136;29453 B09024.114;33352 B09024.137;33472 B09024.117;33496 B09024.138;34004 B09024.118;35698 B09024.139;35739 B09024.121;35925 B09024.140;35975 B09024.122;36275 B09024.141;36329 B09024.125;36338 B09024.142;36378 B09024.126"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07672 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-4347079) 67108864, degreeTerms% "07672 1;07674 -1;19436 -1;20179 -1;19973 -1;20538 -1;23675 -1;23815 -1;23827 -1;24004 -1;27849 -2;29180 -2;28014 -2;29468 -2;33352 -2;33472 -2;33496 -2;34004 -2;35712 -1;35946 -1;35750 -1;35991 -1;36275 -1;36329 -1;36338 -1;36378 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07674 B09024.152;19436 B09024.157;20179 B09024.99;19973 B09024.154;20538 B09024.100;23675 B09024.129;23815 B09024.101;23827 B09024.130;24004 B09024.102;27849 B09024.146;29180 B09024.107;28014 B09024.147;29468 B09024.108;33352 B09024.133;33472 B09024.109;33496 B09024.134;34004 B09024.110;27849 B09024.158;29180 B09024.115;28014 B09024.156;29468 B09024.116;33352 B09024.137;33472 B09024.117;33496 B09024.138;34004 B09024.118;35712 B09024.150;35946 B09024.123;35750 B09024.151;35991 B09024.124;36275 B09024.141;36329 B09024.125;36338 B09024.142;36378 B09024.126"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07672 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1419717) 33554432, degreeTerms% "07672 1;07673 -1;24667 -1;24957 -1;24979 -1;25471 -1;27843 -1;28001 -1;29165 -1;29453 -1;27849 -1;29180 -1;28014 -1;29468 -1;33352 -1;33472 -1;33496 -1;34004 -1;34915 -1;34981 -1;34993 -1;35238 -1;35698 -1;35739 -1;35925 -1;35975 -1;35712 -1;35946 -1;35750 -1;35991 -1;36275 -1;36329 -1;36338 -1;36378 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07673 B09024.143;24667 B09024.144;24957 B09024.103;24979 B09024.145;25471 B09024.104;27843 B09024.131;28001 B09024.105;29165 B09024.132;29453 B09024.106;27849 B09024.146;29180 B09024.107;28014 B09024.147;29468 B09024.108;33352 B09024.133;33472 B09024.109;33496 B09024.134;34004 B09024.110;34915 B09024.148;34981 B09024.119;34993 B09024.149;35238 B09024.120;35698 B09024.139;35739 B09024.121;35925 B09024.140;35975 B09024.122;35712 B09024.150;35946 B09024.123;35750 B09024.151;35991 B09024.124;36275 B09024.141;36329 B09024.125;36338 B09024.142;36378 B09024.126"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1419717) 33554432, degreeTerms% "07672 1;07673 -1;24667 -1;24957 -1;24979 -1;25471 -1;27843 -1;28001 -1;29165 -1;29453 -1;27849 -1;29180 -1;28014 -1;29468 -1;33352 -1;33472 -1;33496 -1;34004 -1;34915 -1;34981 -1;34993 -1;35238 -1;35698 -1;35739 -1;35925 -1;35975 -1;35712 -1;35946 -1;35750 -1;35991 -1;36275 -1;36329 -1;36338 -1;36378 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07678 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (840547) 33554432, degreeTerms% "07678 1;07684 -1;17148 -1;17562 -1;19965 -1;20526 -1;20187 -1;20543 -1;23818 -1;24005 -1;24941 -1;25457 -1;27986 -1;29436 -1;29188 -1;29476 -1;33473 -1;34005 -1;24965 -1;25473 -1;28003 -1;29455 -1;29193 -1;29481 -1;33482 -1;34013 -1;34982 -1;35239 -1;35740 -1;35976 -1;35947 -1;35992 -1;36330 -1;36379 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07684 B09024.152;17148 B09024.95;17562 B09024.96;19965 B09024.97;20526 B09024.98;20187 B09024.99;20543 B09024.100;23818 B09024.101;24005 B09024.102;24941 B09024.103;25457 B09024.104;27986 B09024.105;29436 B09024.106;29188 B09024.107;29476 B09024.108;33473 B09024.109;34005 B09024.110;24965 B09024.111;25473 B09024.112;28003 B09024.113;29455 B09024.114;29193 B09024.115;29481 B09024.116;33482 B09024.117;34013 B09024.118;34982 B09024.119;35239 B09024.120;35740 B09024.121;35976 B09024.122;35947 B09024.123;35992 B09024.124;36330 B09024.125;36379 B09024.126"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07678 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (615273) 33554432, degreeTerms% "07678 1;07683 -1;17162 -1;17562 -1;20198 -1;20526 -1;19974 -1;20543 -1;23829 -1;24005 -1;24971 -1;25457 -1;29148 -1;29436 -1;28016 -1;29476 -1;33497 -1;34005 -1;24980 -1;25473 -1;29167 -1;29455 -1;28021 -1;29481 -1;33503 -1;34013 -1;34994 -1;35239 -1;35926 -1;35976 -1;35751 -1;35992 -1;36339 -1;36379 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07683 B09024.152;17162 B09024.153;17562 B09024.96;20198 B09024.128;20526 B09024.98;19974 B09024.154;20543 B09024.100;23829 B09024.130;24005 B09024.102;24971 B09024.145;25457 B09024.104;29148 B09024.132;29436 B09024.106;28016 B09024.147;29476 B09024.108;33497 B09024.134;34005 B09024.110;24980 B09024.155;25473 B09024.112;29167 B09024.136;29455 B09024.114;28021 B09024.156;29481 B09024.116;33503 B09024.138;34013 B09024.118;34994 B09024.149;35239 B09024.120;35926 B09024.140;35976 B09024.122;35751 B09024.151;35992 B09024.124;36339 B09024.142;36379 B09024.126"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07678 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-21189) 8388608, degreeTerms% "07678 1;07682 -1;19457 -1;19965 -1;20198 -1;20526 -1;23678 -1;23818 -1;23829 -1;24005 -1;27823 -1;27986 -1;29148 -1;29436 -1;33353 -1;33473 -1;33497 -1;34005 -1;27832 -1;28003 -1;29167 -1;29455 -1;33361 -1;33482 -1;33503 -1;34013 -1;35699 -1;35740 -1;35926 -1;35976 -1;36276 -1;36330 -1;36339 -1;36379 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07682 B09024.152;19457 B09024.127;19965 B09024.97;20198 B09024.128;20526 B09024.98;23678 B09024.129;23818 B09024.101;23829 B09024.130;24005 B09024.102;27823 B09024.131;27986 B09024.105;29148 B09024.132;29436 B09024.106;33353 B09024.133;33473 B09024.109;33497 B09024.134;34005 B09024.110;27832 B09024.135;28003 B09024.113;29167 B09024.136;29455 B09024.114;33361 B09024.137;33482 B09024.117;33503 B09024.138;34013 B09024.118;35699 B09024.139;35740 B09024.121;35926 B09024.140;35976 B09024.122;36276 B09024.141;36330 B09024.125;36339 B09024.142;36379 B09024.126"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07678 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (238695) 67108864, degreeTerms% "07678 1;07681 -1;19464 -1;20187 -1;19974 -1;20543 -1;23678 -1;23818 -1;23829 -1;24005 -1;27862 -1;29188 -1;28016 -1;29476 -1;33353 -1;33473 -1;33497 -1;34005 -1;27865 -1;29193 -1;28021 -1;29481 -1;33361 -1;33482 -1;33503 -1;34013 -1;35713 -1;35947 -1;35751 -1;35992 -1;36276 -1;36330 -1;36339 -1;36379 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07681 B09024.152;19464 B09024.157;20187 B09024.99;19974 B09024.154;20543 B09024.100;23678 B09024.129;23818 B09024.101;23829 B09024.130;24005 B09024.102;27862 B09024.146;29188 B09024.107;28016 B09024.147;29476 B09024.108;33353 B09024.133;33473 B09024.109;33497 B09024.134;34005 B09024.110;27865 B09024.158;29193 B09024.115;28021 B09024.156;29481 B09024.116;33361 B09024.137;33482 B09024.117;33503 B09024.138;34013 B09024.118;35713 B09024.150;35947 B09024.123;35751 B09024.151;35992 B09024.124;36276 B09024.141;36330 B09024.125;36339 B09024.142;36379 B09024.126"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07678 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-445019) 67108864, degreeTerms% "07678 1;07680 -1;24654 -1;24941 -1;24971 -1;25457 -1;27823 -1;27986 -1;29148 -1;29436 -1;27862 -1;29188 -1;28016 -1;29476 -1;33353 -1;33473 -1;33497 -1;34005 -1;34916 -1;34982 -1;34994 -1;35239 -1;35699 -1;35740 -1;35926 -1;35976 -1;35713 -1;35947 -1;35751 -1;35992 -1;36276 -1;36330 -1;36339 -1;36379 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07680 B09024.152;24654 B09024.144;24941 B09024.103;24971 B09024.145;25457 B09024.104;27823 B09024.131;27986 B09024.105;29148 B09024.132;29436 B09024.106;27862 B09024.146;29188 B09024.107;28016 B09024.147;29476 B09024.108;33353 B09024.133;33473 B09024.109;33497 B09024.134;34005 B09024.110;34916 B09024.148;34982 B09024.119;34994 B09024.149;35239 B09024.120;35699 B09024.139;35740 B09024.121;35926 B09024.140;35976 B09024.122;35713 B09024.150;35947 B09024.123;35751 B09024.151;35992 B09024.124;36276 B09024.141;36330 B09024.125;36339 B09024.142;36379 B09024.126"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07678 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-56869) 8388608, degreeTerms% "07678 1;07679 -1;24668 -1;24965 -1;24980 -1;25473 -1;27832 -1;28003 -1;29167 -1;29455 -1;27865 -1;29193 -1;28021 -1;29481 -1;33361 -1;33482 -1;33503 -1;34013 -1;34916 -1;34982 -1;34994 -1;35239 -1;35699 -1;35740 -1;35926 -1;35976 -1;35713 -1;35947 -1;35751 -1;35992 -1;36276 -1;36330 -1;36339 -1;36379 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07679 B09024.152;24668 B09024.159;24965 B09024.111;24980 B09024.155;25473 B09024.112;27832 B09024.135;28003 B09024.113;29167 B09024.136;29455 B09024.114;27865 B09024.158;29193 B09024.115;28021 B09024.156;29481 B09024.116;33361 B09024.137;33482 B09024.117;33503 B09024.138;34013 B09024.118;34916 B09024.148;34982 B09024.119;34994 B09024.149;35239 B09024.120;35699 B09024.139;35740 B09024.121;35926 B09024.140;35976 B09024.122;35713 B09024.150;35947 B09024.123;35751 B09024.151;35992 B09024.124;36276 B09024.141;36330 B09024.125;36339 B09024.142;36379 B09024.126"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07685 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-264291) 33554432, degreeTerms% "07685 1;07690 -1;17149 -1;17563 -1;19966 -1;20527 -1;20188 -1;20544 -1;23819 -1;24006 -1;24944 -2;25460 -2;27988 -2;29438 -2;29189 -2;29477 -2;33474 -2;34006 -2;34983 -1;35240 -1;35741 -1;35977 -1;35948 -1;35993 -1;36331 -1;36380 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07690 B09024.152;17149 B09024.95;17563 B09024.96;19966 B09024.97;20527 B09024.98;20188 B09024.99;20544 B09024.100;23819 B09024.101;24006 B09024.102;24944 B09024.103;25460 B09024.104;27988 B09024.105;29438 B09024.106;29189 B09024.107;29477 B09024.108;33474 B09024.109;34006 B09024.110;24944 B09024.111;25460 B09024.112;27988 B09024.113;29438 B09024.114;29189 B09024.115;29477 B09024.116;33474 B09024.117;34006 B09024.118;34983 B09024.119;35240 B09024.120;35741 B09024.121;35977 B09024.122;35948 B09024.123;35993 B09024.124;36331 B09024.125;36380 B09024.126"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07685 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (55997) 33554432, degreeTerms% "07685 1;07689 -1;17163 -1;17563 -1;20199 -1;20527 -1;19975 -1;20544 -1;23830 -1;24006 -1;24973 -2;25460 -2;29150 -2;29438 -2;28017 -2;29477 -2;33498 -2;34006 -2;34995 -1;35240 -1;35927 -1;35977 -1;35752 -1;35993 -1;36340 -1;36380 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07689 B09024.152;17163 B09024.153;17563 B09024.96;20199 B09024.128;20527 B09024.98;19975 B09024.154;20544 B09024.100;23830 B09024.130;24006 B09024.102;24973 B09024.145;25460 B09024.104;29150 B09024.132;29438 B09024.106;28017 B09024.147;29477 B09024.108;33498 B09024.134;34006 B09024.110;24973 B09024.155;25460 B09024.112;29150 B09024.136;29438 B09024.114;28017 B09024.156;29477 B09024.116;33498 B09024.138;34006 B09024.118;34995 B09024.149;35240 B09024.120;35927 B09024.140;35977 B09024.122;35752 B09024.151;35993 B09024.124;36340 B09024.142;36380 B09024.126"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07685 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-76683) 67108864, degreeTerms% "07685 1;07688 -1;19458 -1;19966 -1;20199 -1;20527 -1;23679 -1;23819 -1;23830 -1;24006 -1;27824 -2;27988 -2;29150 -2;29438 -2;33354 -2;33474 -2;33498 -2;34006 -2;35700 -1;35741 -1;35927 -1;35977 -1;36277 -1;36331 -1;36340 -1;36380 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07688 B09024.152;19458 B09024.127;19966 B09024.97;20199 B09024.128;20527 B09024.98;23679 B09024.129;23819 B09024.101;23830 B09024.130;24006 B09024.102;27824 B09024.131;27988 B09024.105;29150 B09024.132;29438 B09024.106;33354 B09024.133;33474 B09024.109;33498 B09024.134;34006 B09024.110;27824 B09024.135;27988 B09024.113;29150 B09024.136;29438 B09024.114;33354 B09024.137;33474 B09024.117;33498 B09024.138;34006 B09024.118;35700 B09024.139;35741 B09024.121;35927 B09024.140;35977 B09024.122;36277 B09024.141;36331 B09024.125;36340 B09024.142;36380 B09024.126"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07685 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (1402167) 67108864, degreeTerms% "07685 1;07687 -1;19465 -1;20188 -1;19975 -1;20544 -1;23679 -1;23819 -1;23830 -1;24006 -1;27863 -2;29189 -2;28017 -2;29477 -2;33354 -2;33474 -2;33498 -2;34006 -2;35714 -1;35948 -1;35752 -1;35993 -1;36277 -1;36331 -1;36340 -1;36380 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07687 B09024.152;19465 B09024.157;20188 B09024.99;19975 B09024.154;20544 B09024.100;23679 B09024.129;23819 B09024.101;23830 B09024.130;24006 B09024.102;27863 B09024.146;29189 B09024.107;28017 B09024.147;29477 B09024.108;33354 B09024.133;33474 B09024.109;33498 B09024.134;34006 B09024.110;27863 B09024.158;29189 B09024.115;28017 B09024.156;29477 B09024.116;33354 B09024.137;33474 B09024.117;33498 B09024.138;34006 B09024.118;35714 B09024.150;35948 B09024.123;35752 B09024.151;35993 B09024.124;36277 B09024.141;36331 B09024.125;36340 B09024.142;36380 B09024.126"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07685 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-618661) 33554432, degreeTerms% "07685 1;07686 -1;24656 -1;24944 -1;24973 -1;25460 -1;27824 -1;27988 -1;29150 -1;29438 -1;27863 -1;29189 -1;28017 -1;29477 -1;33354 -1;33474 -1;33498 -1;34006 -1;34917 -1;34983 -1;34995 -1;35240 -1;35700 -1;35741 -1;35927 -1;35977 -1;35714 -1;35948 -1;35752 -1;35993 -1;36277 -1;36331 -1;36340 -1;36380 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07686 B09024.143;24656 B09024.144;24944 B09024.103;24973 B09024.145;25460 B09024.104;27824 B09024.131;27988 B09024.105;29150 B09024.132;29438 B09024.106;27863 B09024.146;29189 B09024.107;28017 B09024.147;29477 B09024.108;33354 B09024.133;33474 B09024.109;33498 B09024.134;34006 B09024.110;34917 B09024.148;34983 B09024.119;34995 B09024.149;35240 B09024.120;35700 B09024.139;35741 B09024.121;35927 B09024.140;35977 B09024.122;35714 B09024.150;35948 B09024.123;35752 B09024.151;35993 B09024.124;36277 B09024.141;36331 B09024.125;36340 B09024.142;36380 B09024.126"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09136
end
