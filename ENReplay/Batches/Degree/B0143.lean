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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957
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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958
public import ENReplay.Keys.P033
public import ENReplay.Keys.P036
public import ENReplay.Keys.P050
public import ENReplay.Keys.P054
public import ENReplay.Keys.P060

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows09152

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07685 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-618661) 33554432, degreeTerms% "07685 1;07686 -1;24656 -1;24944 -1;24973 -1;25460 -1;27824 -1;27988 -1;29150 -1;29438 -1;27863 -1;29189 -1;28017 -1;29477 -1;33354 -1;33474 -1;33498 -1;34006 -1;34917 -1;34983 -1;34995 -1;35240 -1;35700 -1;35741 -1;35927 -1;35977 -1;35714 -1;35948 -1;35752 -1;35993 -1;36277 -1;36331 -1;36340 -1;36380 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07686 B09024.143;24656 B09024.144;24944 B09024.103;24973 B09024.145;25460 B09024.104;27824 B09024.131;27988 B09024.105;29150 B09024.132;29438 B09024.106;27863 B09024.146;29189 B09024.107;28017 B09024.147;29477 B09024.108;33354 B09024.133;33474 B09024.109;33498 B09024.134;34006 B09024.110;34917 B09024.148;34983 B09024.119;34995 B09024.149;35240 B09024.120;35700 B09024.139;35741 B09024.121;35927 B09024.140;35977 B09024.122;35714 B09024.150;35948 B09024.123;35752 B09024.151;35993 B09024.124;36277 B09024.141;36331 B09024.125;36340 B09024.142;36380 B09024.126"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07691 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-15541) 2097152, degreeTerms% "07691 1;07695 -1;17152 -1;17564 -1;19968 -1;20530 -2;20190 -1;23821 -1;24007 -1;24945 -1;25462 -1;27990 -1;29441 -2;29153 -1;33476 -1;34007 -1;24968 -1;25474 -1;28006 -1;29459 -2;29171 -1;33485 -1;34014 -1;34985 -1;35241 -1;35743 -1;35980 -2;35930 -1;36333 -1;36381 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07695 B09024.94;17152 B09024.95;17564 B09024.96;19968 B09024.97;20530 B09024.98;20190 B09024.99;20530 B09024.100;23821 B09024.101;24007 B09024.102;24945 B09024.103;25462 B09024.104;27990 B09024.105;29441 B09024.106;29153 B09024.107;29441 B09024.108;33476 B09024.109;34007 B09024.110;24968 B09024.111;25474 B09024.112;28006 B09024.113;29459 B09024.114;29171 B09024.115;29459 B09024.116;33485 B09024.117;34014 B09024.118;34985 B09024.119;35241 B09024.120;35743 B09024.121;35980 B09024.122;35930 B09024.123;35980 B09024.124;36333 B09024.125;36381 B09024.126"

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
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07691 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-15541) 2097152, degreeTerms% "07691 1;07695 -1;17152 -1;17564 -1;20190 -1;20530 -2;19968 -1;23821 -1;24007 -1;24945 -1;25462 -1;29153 -1;29441 -2;27990 -1;33476 -1;34007 -1;24968 -1;25474 -1;29171 -1;29459 -2;28006 -1;33485 -1;34014 -1;34985 -1;35241 -1;35930 -1;35980 -2;35743 -1;36333 -1;36381 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07695 B09024.94;17152 B09024.95;17564 B09024.96;19968 B09024.97;20530 B09024.98;20190 B09024.99;20530 B09024.100;23821 B09024.101;24007 B09024.102;24945 B09024.103;25462 B09024.104;27990 B09024.105;29441 B09024.106;29153 B09024.107;29441 B09024.108;33476 B09024.109;34007 B09024.110;24968 B09024.111;25474 B09024.112;28006 B09024.113;29459 B09024.114;29171 B09024.115;29459 B09024.116;33485 B09024.117;34014 B09024.118;34985 B09024.119;35241 B09024.120;35743 B09024.121;35980 B09024.122;35930 B09024.123;35980 B09024.124;36333 B09024.125;36381 B09024.126"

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
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07691 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1618773) 33554432, degreeTerms% "07691 1;07694 -1;19460 -1;19968 -1;20190 -1;20530 -1;23680 -1;23821 -2;24007 -1;27829 -1;27990 -1;29153 -1;29441 -1;33355 -1;33476 -2;34007 -1;27838 -1;28006 -1;29171 -1;29459 -1;33362 -1;33485 -2;34014 -1;35702 -1;35743 -1;35930 -1;35980 -1;36278 -1;36333 -2;36381 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07694 B09024.94;19460 B09024.127;19968 B09024.97;20190 B09024.128;20530 B09024.98;23680 B09024.129;23821 B09024.101;23821 B09024.130;24007 B09024.102;27829 B09024.131;27990 B09024.105;29153 B09024.132;29441 B09024.106;33355 B09024.133;33476 B09024.109;33476 B09024.134;34007 B09024.110;27838 B09024.135;28006 B09024.113;29171 B09024.136;29459 B09024.114;33362 B09024.137;33485 B09024.117;33485 B09024.138;34014 B09024.118;35702 B09024.139;35743 B09024.121;35930 B09024.140;35980 B09024.122;36278 B09024.141;36333 B09024.125;36333 B09024.142;36381 B09024.126"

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
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07691 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1618773) 33554432, degreeTerms% "07691 1;07694 -1;19460 -1;20190 -1;19968 -1;20530 -1;23680 -1;23821 -2;24007 -1;27829 -1;29153 -1;27990 -1;29441 -1;33355 -1;33476 -2;34007 -1;27838 -1;29171 -1;28006 -1;29459 -1;33362 -1;33485 -2;34014 -1;35702 -1;35930 -1;35743 -1;35980 -1;36278 -1;36333 -2;36381 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07694 B09024.94;19460 B09024.127;19968 B09024.97;20190 B09024.128;20530 B09024.98;23680 B09024.129;23821 B09024.101;23821 B09024.130;24007 B09024.102;27829 B09024.131;27990 B09024.105;29153 B09024.132;29441 B09024.106;33355 B09024.133;33476 B09024.109;33476 B09024.134;34007 B09024.110;27838 B09024.135;28006 B09024.113;29171 B09024.136;29459 B09024.114;33362 B09024.137;33485 B09024.117;33485 B09024.138;34014 B09024.118;35702 B09024.139;35743 B09024.121;35930 B09024.140;35980 B09024.122;36278 B09024.141;36333 B09024.125;36333 B09024.142;36381 B09024.126"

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
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07691 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-659761) 8388608, degreeTerms% "07691 1;07693 -1;24657 -1;24945 -2;25462 -1;27829 -2;27990 -2;29153 -2;29441 -2;33355 -1;33476 -2;34007 -1;34918 -1;34985 -2;35241 -1;35702 -2;35743 -2;35930 -2;35980 -2;36278 -1;36333 -2;36381 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07693 B09024.152;24657 B09024.144;24945 B09024.103;24945 B09024.145;25462 B09024.104;27829 B09024.131;27990 B09024.105;29153 B09024.132;29441 B09024.106;27829 B09024.146;29153 B09024.107;27990 B09024.147;29441 B09024.108;33355 B09024.133;33476 B09024.109;33476 B09024.134;34007 B09024.110;34918 B09024.148;34985 B09024.119;34985 B09024.149;35241 B09024.120;35702 B09024.139;35743 B09024.121;35930 B09024.140;35980 B09024.122;35702 B09024.150;35930 B09024.123;35743 B09024.151;35980 B09024.124;36278 B09024.141;36333 B09024.125;36333 B09024.142;36381 B09024.126"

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

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07691 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-916321) 16777216, degreeTerms% "07691 1;07692 -1;24669 -1;24968 -2;25474 -1;27838 -2;28006 -2;29171 -2;29459 -2;33362 -1;33485 -2;34014 -1;34918 -1;34985 -2;35241 -1;35702 -2;35743 -2;35930 -2;35980 -2;36278 -1;36333 -2;36381 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07692 B09024.152;24669 B09024.159;24968 B09024.111;24968 B09024.155;25474 B09024.112;27838 B09024.135;28006 B09024.113;29171 B09024.136;29459 B09024.114;27838 B09024.158;29171 B09024.115;28006 B09024.156;29459 B09024.116;33362 B09024.137;33485 B09024.117;33485 B09024.138;34014 B09024.118;34918 B09024.148;34985 B09024.119;34985 B09024.149;35241 B09024.120;35702 B09024.139;35743 B09024.121;35930 B09024.140;35980 B09024.122;35702 B09024.150;35930 B09024.123;35743 B09024.151;35980 B09024.124;36278 B09024.141;36333 B09024.125;36333 B09024.142;36381 B09024.126"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07696 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-372789) 16777216, degreeTerms% "07696 1;07699 -1;17153 -1;17565 -1;19969 -1;20531 -2;20191 -1;23822 -1;24008 -1;24947 -1;25464 -2;27991 -1;29442 -2;29170 -1;29458 -2;33477 -1;34008 -2;24966 -1;28005 -1;29154 -1;33484 -1;34986 -1;35242 -1;35744 -1;35981 -2;35931 -1;36334 -1;36382 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07699 B09024.162;17153 B09024.95;17565 B09024.96;19969 B09024.97;20531 B09024.98;20191 B09024.99;20531 B09024.163;23822 B09024.101;24008 B09024.102;24947 B09024.103;25464 B09024.104;27991 B09024.105;29442 B09024.106;29170 B09024.107;29458 B09024.108;33477 B09024.109;34008 B09024.110;24966 B09024.111;25464 B09024.164;28005 B09024.113;29458 B09024.114;29154 B09024.115;29442 B09024.116;33484 B09024.117;34008 B09024.165;34986 B09024.119;35242 B09024.120;35744 B09024.121;35981 B09024.122;35931 B09024.166;35981 B09024.167;36334 B09024.125;36382 B09024.126"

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
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07696 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-372789) 16777216, degreeTerms% "07696 1;07699 -1;17153 -1;17565 -1;20191 -1;20531 -2;19969 -1;23822 -1;24008 -1;24966 -1;25464 -2;29154 -1;29442 -2;28005 -1;29458 -2;33484 -1;34008 -2;24947 -1;29170 -1;27991 -1;33477 -1;34986 -1;35242 -1;35931 -1;35981 -2;35744 -1;36334 -1;36382 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07699 B09024.162;17153 B09024.95;17565 B09024.96;19969 B09024.97;20531 B09024.98;20191 B09024.99;20531 B09024.163;23822 B09024.101;24008 B09024.102;24947 B09024.103;25464 B09024.104;27991 B09024.105;29442 B09024.106;29170 B09024.107;29458 B09024.108;33477 B09024.109;34008 B09024.110;24966 B09024.111;25464 B09024.164;28005 B09024.113;29458 B09024.114;29154 B09024.115;29442 B09024.116;33484 B09024.117;34008 B09024.165;34986 B09024.119;35242 B09024.120;35744 B09024.121;35981 B09024.122;35931 B09024.166;35981 B09024.167;36334 B09024.125;36382 B09024.126"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07696 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2178139) 67108864, degreeTerms% "07696 1;07698 -1;19461 -1;19969 -1;20191 -1;20531 -1;23681 -1;23822 -2;24008 -1;27830 -1;27991 -1;29154 -1;29442 -1;33356 -2;33477 -2;33484 -2;34008 -2;27837 -1;28005 -1;29170 -1;29458 -1;35703 -1;35744 -1;35931 -1;35981 -1;36279 -1;36334 -2;36382 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07698 B09024.162;19461 B09024.127;19969 B09024.97;20191 B09024.168;20531 B09024.98;23681 B09024.129;23822 B09024.101;23822 B09024.169;24008 B09024.102;27830 B09024.131;27991 B09024.105;29154 B09024.132;29442 B09024.106;33356 B09024.133;33477 B09024.109;33484 B09024.134;34008 B09024.110;27837 B09024.135;28005 B09024.113;29170 B09024.136;29458 B09024.114;33356 B09024.170;33484 B09024.117;33477 B09024.138;34008 B09024.165;35703 B09024.139;35744 B09024.121;35931 B09024.140;35981 B09024.122;36279 B09024.141;36334 B09024.125;36334 B09024.171;36382 B09024.126"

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
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07696 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2178139) 67108864, degreeTerms% "07696 1;07698 -1;19461 -1;20191 -1;19969 -1;20531 -1;23681 -1;23822 -2;24008 -1;27837 -1;29170 -1;28005 -1;29458 -1;33356 -2;33477 -2;33484 -2;34008 -2;27830 -1;29154 -1;27991 -1;29442 -1;35703 -1;35931 -1;35744 -1;35981 -1;36279 -1;36334 -2;36382 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07698 B09024.162;19461 B09024.127;19969 B09024.97;20191 B09024.168;20531 B09024.98;23681 B09024.129;23822 B09024.101;23822 B09024.169;24008 B09024.102;27830 B09024.131;27991 B09024.105;29154 B09024.132;29442 B09024.106;33356 B09024.133;33477 B09024.109;33484 B09024.134;34008 B09024.110;27837 B09024.135;28005 B09024.113;29170 B09024.136;29458 B09024.114;33356 B09024.170;33484 B09024.117;33477 B09024.138;34008 B09024.165;35703 B09024.139;35744 B09024.121;35931 B09024.140;35981 B09024.122;36279 B09024.141;36334 B09024.125;36334 B09024.171;36382 B09024.126"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07696 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-350705) 8388608, degreeTerms% "07696 1;07697 -1;24659 -1;24947 -1;24966 -1;25464 -1;27830 -1;27991 -1;29154 -1;29442 -1;27837 -1;29170 -1;28005 -1;29458 -1;33356 -1;33477 -1;33484 -1;34008 -1;34919 -1;34986 -2;35242 -1;35703 -2;35744 -2;35931 -2;35981 -2;36279 -1;36334 -2;36382 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07697 B09024.162;24659 B09024.144;24947 B09024.103;24966 B09024.145;25464 B09024.104;27830 B09024.131;27991 B09024.105;29154 B09024.132;29442 B09024.106;27837 B09024.146;29170 B09024.107;28005 B09024.147;29458 B09024.108;33356 B09024.133;33477 B09024.109;33484 B09024.134;34008 B09024.110;34919 B09024.148;34986 B09024.119;34986 B09024.172;35242 B09024.120;35703 B09024.139;35744 B09024.121;35931 B09024.140;35981 B09024.122;35703 B09024.173;35931 B09024.166;35744 B09024.174;35981 B09024.167;36279 B09024.141;36334 B09024.125;36334 B09024.171;36382 B09024.126"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07696 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-350705) 8388608, degreeTerms% "07696 1;07697 -1;24659 -1;24966 -1;24947 -1;25464 -1;27837 -1;28005 -1;29170 -1;29458 -1;27830 -1;29154 -1;27991 -1;29442 -1;33356 -1;33484 -1;33477 -1;34008 -1;34919 -1;34986 -2;35242 -1;35703 -2;35744 -2;35931 -2;35981 -2;36279 -1;36334 -2;36382 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07697 B09024.162;24659 B09024.144;24947 B09024.103;24966 B09024.145;25464 B09024.104;27830 B09024.131;27991 B09024.105;29154 B09024.132;29442 B09024.106;27837 B09024.146;29170 B09024.107;28005 B09024.147;29458 B09024.108;33356 B09024.133;33477 B09024.109;33484 B09024.134;34008 B09024.110;34919 B09024.148;34986 B09024.119;34986 B09024.172;35242 B09024.120;35703 B09024.139;35744 B09024.121;35931 B09024.140;35981 B09024.122;35703 B09024.173;35931 B09024.166;35744 B09024.174;35981 B09024.167;36279 B09024.141;36334 B09024.125;36334 B09024.171;36382 B09024.126"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07700 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-219015) 67108864, degreeTerms% "07700 1;07706 -1;17154 -1;17566 -1;19970 -1;20533 -1;20192 -1;20546 -1;23823 -1;24011 -1;24949 -1;25465 -1;27993 -1;29444 -1;29191 -1;29479 -1;33481 -1;34012 -1;24970 -1;25475 -1;28008 -1;29461 -1;29195 -1;29483 -1;33489 -1;34018 -1;34989 -1;35245 -1;35745 -1;35982 -1;35952 -1;35996 -1;36335 -1;36383 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07706 B09024.152;17154 B09024.95;17566 B09024.96;19970 B09024.97;20533 B09024.98;20192 B09024.99;20546 B09024.100;23823 B09024.101;24011 B09024.102;24949 B09024.103;25465 B09024.104;27993 B09024.105;29444 B09024.106;29191 B09024.107;29479 B09024.108;33481 B09024.109;34012 B09024.110;24970 B09024.111;25475 B09024.112;28008 B09024.113;29461 B09024.114;29195 B09024.115;29483 B09024.116;33489 B09024.117;34018 B09024.118;34989 B09024.119;35245 B09024.120;35745 B09024.121;35982 B09024.122;35952 B09024.123;35996 B09024.124;36335 B09024.125;36383 B09024.126"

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
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07700 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1377543) 33554432, degreeTerms% "07700 1;07705 -1;17164 -1;17566 -1;20200 -1;20533 -1;19976 -1;20546 -1;23831 -1;24011 -1;24975 -1;25465 -1;29156 -1;29444 -1;28019 -1;29479 -1;33502 -1;34012 -1;24982 -1;25475 -1;29173 -1;29461 -1;28023 -1;29483 -1;33507 -1;34018 -1;34998 -1;35245 -1;35935 -1;35982 -1;35755 -1;35996 -1;36341 -1;36383 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07705 B09024.152;17164 B09024.153;17566 B09024.96;20200 B09024.128;20533 B09024.98;19976 B09024.154;20546 B09024.100;23831 B09024.130;24011 B09024.102;24975 B09024.145;25465 B09024.104;29156 B09024.132;29444 B09024.106;28019 B09024.147;29479 B09024.108;33502 B09024.134;34012 B09024.110;24982 B09024.155;25475 B09024.112;29173 B09024.136;29461 B09024.114;28023 B09024.156;29483 B09024.116;33507 B09024.138;34018 B09024.118;34998 B09024.149;35245 B09024.120;35935 B09024.140;35982 B09024.122;35755 B09024.151;35996 B09024.124;36341 B09024.142;36383 B09024.126"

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
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07700 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3355329) 67108864, degreeTerms% "07700 1;07704 -1;19445 -1;19970 -1;20200 -1;20533 -1;23682 -1;23823 -1;23831 -1;24011 -1;27828 -1;27993 -1;29156 -1;29444 -1;33360 -1;33481 -1;33502 -1;34012 -1;27836 -1;28008 -1;29173 -1;29461 -1;33366 -1;33489 -1;33507 -1;34018 -1;35707 -1;35745 -1;35935 -1;35982 -1;36280 -1;36335 -1;36341 -1;36383 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07704 B09024.152;19445 B09024.127;19970 B09024.97;20200 B09024.128;20533 B09024.98;23682 B09024.129;23823 B09024.101;23831 B09024.130;24011 B09024.102;27828 B09024.131;27993 B09024.105;29156 B09024.132;29444 B09024.106;33360 B09024.133;33481 B09024.109;33502 B09024.134;34012 B09024.110;27836 B09024.135;28008 B09024.113;29173 B09024.136;29461 B09024.114;33366 B09024.137;33489 B09024.117;33507 B09024.138;34018 B09024.118;35707 B09024.139;35745 B09024.121;35935 B09024.140;35982 B09024.122;36280 B09024.141;36335 B09024.125;36341 B09024.142;36383 B09024.126"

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

end EN.Certificate.ReplayDegreeRows.Rows09152
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09168

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07700 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-499353) 16777216, degreeTerms% "07700 1;07703 -1;19447 -1;20192 -1;19976 -1;20546 -1;23682 -1;23823 -1;23831 -1;24011 -1;27859 -1;29191 -1;28019 -1;29479 -1;33360 -1;33481 -1;33502 -1;34012 -1;27860 -1;29195 -1;28023 -1;29483 -1;33366 -1;33489 -1;33507 -1;34018 -1;35718 -1;35952 -1;35755 -1;35996 -1;36280 -1;36335 -1;36341 -1;36383 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07703 B09024.152;19447 B09024.157;20192 B09024.99;19976 B09024.154;20546 B09024.100;23682 B09024.129;23823 B09024.101;23831 B09024.130;24011 B09024.102;27859 B09024.146;29191 B09024.107;28019 B09024.147;29479 B09024.108;33360 B09024.133;33481 B09024.109;33502 B09024.134;34012 B09024.110;27860 B09024.158;29195 B09024.115;28023 B09024.156;29483 B09024.116;33366 B09024.137;33489 B09024.117;33507 B09024.138;34018 B09024.118;35718 B09024.150;35952 B09024.123;35755 B09024.151;35996 B09024.124;36280 B09024.141;36335 B09024.125;36341 B09024.142;36383 B09024.126"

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
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07700 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3779653) 67108864, degreeTerms% "07700 1;07702 -1;24661 -1;24949 -1;24975 -1;25465 -1;27828 -1;27993 -1;29156 -1;29444 -1;27859 -1;29191 -1;28019 -1;29479 -1;33360 -1;33481 -1;33502 -1;34012 -1;34922 -1;34989 -1;34998 -1;35245 -1;35707 -1;35745 -1;35935 -1;35982 -1;35718 -1;35952 -1;35755 -1;35996 -1;36280 -1;36335 -1;36341 -1;36383 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07702 B09024.152;24661 B09024.144;24949 B09024.103;24975 B09024.145;25465 B09024.104;27828 B09024.131;27993 B09024.105;29156 B09024.132;29444 B09024.106;27859 B09024.146;29191 B09024.107;28019 B09024.147;29479 B09024.108;33360 B09024.133;33481 B09024.109;33502 B09024.134;34012 B09024.110;34922 B09024.148;34989 B09024.119;34998 B09024.149;35245 B09024.120;35707 B09024.139;35745 B09024.121;35935 B09024.140;35982 B09024.122;35718 B09024.150;35952 B09024.123;35755 B09024.151;35996 B09024.124;36280 B09024.141;36335 B09024.125;36341 B09024.142;36383 B09024.126"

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
  DegreeReuse.fromVerified 4 ⟨957, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07700 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2820931) 67108864, degreeTerms% "07700 1;07701 -1;24671 -1;24970 -1;24982 -1;25475 -1;27836 -1;28008 -1;29173 -1;29461 -1;27860 -1;29195 -1;28023 -1;29483 -1;33366 -1;33489 -1;33507 -1;34018 -1;34922 -1;34989 -1;34998 -1;35245 -1;35707 -1;35745 -1;35935 -1;35982 -1;35718 -1;35952 -1;35755 -1;35996 -1;36280 -1;36335 -1;36341 -1;36383 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07701 B09024.152;24671 B09024.159;24970 B09024.111;24982 B09024.155;25475 B09024.112;27836 B09024.135;28008 B09024.113;29173 B09024.136;29461 B09024.114;27860 B09024.158;29195 B09024.115;28023 B09024.156;29483 B09024.116;33366 B09024.137;33489 B09024.117;33507 B09024.138;34018 B09024.118;34922 B09024.148;34989 B09024.119;34998 B09024.149;35245 B09024.120;35707 B09024.139;35745 B09024.121;35935 B09024.140;35982 B09024.122;35718 B09024.150;35952 B09024.123;35755 B09024.151;35996 B09024.124;36280 B09024.141;36335 B09024.125;36341 B09024.142;36383 B09024.126"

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
  DegreeReuse.fromVerified 4 ⟨957, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07707 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (370399) 33554432, degreeTerms% "07707 1;07710 -1;17165 -1;17567 -1;19977 -1;20549 -2;20202 -1;23833 -1;24015 -1;24985 -2;25477 -2;28028 -2;29488 -4;29200 -2;33517 -2;34025 -2;35002 -1;35249 -1;35756 -1;35997 -2;35959 -1;36342 -1;36384 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07710 B09024.94;17165 B09024.95;17567 B09024.96;19977 B09024.97;20549 B09024.98;20202 B09024.99;20549 B09024.100;23833 B09024.101;24015 B09024.102;24985 B09024.103;25477 B09024.104;28028 B09024.105;29488 B09024.106;29200 B09024.107;29488 B09024.108;33517 B09024.109;34025 B09024.110;24985 B09024.111;25477 B09024.112;28028 B09024.113;29488 B09024.114;29200 B09024.115;29488 B09024.116;33517 B09024.117;34025 B09024.118;35002 B09024.119;35249 B09024.120;35756 B09024.121;35997 B09024.122;35959 B09024.123;35997 B09024.124;36342 B09024.125;36384 B09024.126"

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
  DegreeReuse.fromVerified 4 ⟨957, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07707 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (370399) 33554432, degreeTerms% "07707 1;07710 -1;17165 -1;17567 -1;20202 -1;20549 -2;19977 -1;23833 -1;24015 -1;24985 -2;25477 -2;29200 -2;29488 -4;28028 -2;33517 -2;34025 -2;35002 -1;35249 -1;35959 -1;35997 -2;35756 -1;36342 -1;36384 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07710 B09024.94;17165 B09024.95;17567 B09024.96;19977 B09024.97;20549 B09024.98;20202 B09024.99;20549 B09024.100;23833 B09024.101;24015 B09024.102;24985 B09024.103;25477 B09024.104;28028 B09024.105;29488 B09024.106;29200 B09024.107;29488 B09024.108;33517 B09024.109;34025 B09024.110;24985 B09024.111;25477 B09024.112;28028 B09024.113;29488 B09024.114;29200 B09024.115;29488 B09024.116;33517 B09024.117;34025 B09024.118;35002 B09024.119;35249 B09024.120;35756 B09024.121;35997 B09024.122;35959 B09024.123;35997 B09024.124;36342 B09024.125;36384 B09024.126"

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
  DegreeReuse.fromVerified 4 ⟨957, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07707 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-103607) 2097152, degreeTerms% "07707 1;07709 -1;19442 -1;19977 -1;20202 -1;20549 -1;23685 -1;23833 -2;24015 -1;27858 -2;28028 -2;29200 -2;29488 -2;33373 -2;33517 -4;34025 -2;35725 -1;35756 -1;35959 -1;35997 -1;36281 -1;36342 -2;36384 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07709 B09024.94;19442 B09024.127;19977 B09024.97;20202 B09024.128;20549 B09024.98;23685 B09024.129;23833 B09024.101;23833 B09024.130;24015 B09024.102;27858 B09024.131;28028 B09024.105;29200 B09024.132;29488 B09024.106;33373 B09024.133;33517 B09024.109;33517 B09024.134;34025 B09024.110;27858 B09024.135;28028 B09024.113;29200 B09024.136;29488 B09024.114;33373 B09024.137;33517 B09024.117;33517 B09024.138;34025 B09024.118;35725 B09024.139;35756 B09024.121;35959 B09024.140;35997 B09024.122;36281 B09024.141;36342 B09024.125;36342 B09024.142;36384 B09024.126"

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
  DegreeReuse.fromVerified 4 ⟨957, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07707 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-103607) 2097152, degreeTerms% "07707 1;07709 -1;19442 -1;20202 -1;19977 -1;20549 -1;23685 -1;23833 -2;24015 -1;27858 -2;29200 -2;28028 -2;29488 -2;33373 -2;33517 -4;34025 -2;35725 -1;35959 -1;35756 -1;35997 -1;36281 -1;36342 -2;36384 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07709 B09024.94;19442 B09024.127;19977 B09024.97;20202 B09024.128;20549 B09024.98;23685 B09024.129;23833 B09024.101;23833 B09024.130;24015 B09024.102;27858 B09024.131;28028 B09024.105;29200 B09024.132;29488 B09024.106;33373 B09024.133;33517 B09024.109;33517 B09024.134;34025 B09024.110;27858 B09024.135;28028 B09024.113;29200 B09024.136;29488 B09024.114;33373 B09024.137;33517 B09024.117;33517 B09024.138;34025 B09024.118;35725 B09024.139;35756 B09024.121;35959 B09024.140;35997 B09024.122;36281 B09024.141;36342 B09024.125;36342 B09024.142;36384 B09024.126"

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
  DegreeReuse.fromVerified 4 ⟨957, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07707 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (1673337) 67108864, degreeTerms% "07707 1;07708 -1;24674 -1;24985 -2;25477 -1;27858 -2;28028 -2;29200 -2;29488 -2;33373 -1;33517 -2;34025 -1;34926 -1;35002 -2;35249 -1;35725 -2;35756 -2;35959 -2;35997 -2;36281 -1;36342 -2;36384 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07708 B09024.143;24674 B09024.144;24985 B09024.103;24985 B09024.145;25477 B09024.104;27858 B09024.131;28028 B09024.105;29200 B09024.132;29488 B09024.106;27858 B09024.146;29200 B09024.107;28028 B09024.147;29488 B09024.108;33373 B09024.133;33517 B09024.109;33517 B09024.134;34025 B09024.110;34926 B09024.148;35002 B09024.119;35002 B09024.149;35249 B09024.120;35725 B09024.139;35756 B09024.121;35959 B09024.140;35997 B09024.122;35725 B09024.150;35959 B09024.123;35756 B09024.151;35997 B09024.124;36281 B09024.141;36342 B09024.125;36342 B09024.142;36384 B09024.126"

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

noncomputable def row8 : WeightedRow := ⟨mkRat (1673337) 67108864, degreeTerms% "07707 1;07708 -1;24674 -1;24985 -2;25477 -1;27858 -2;28028 -2;29200 -2;29488 -2;33373 -1;33517 -2;34025 -1;34926 -1;35002 -2;35249 -1;35725 -2;35756 -2;35959 -2;35997 -2;36281 -1;36342 -2;36384 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07711 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (256659) 67108864, degreeTerms% "07711 1;07716 -1;17166 -1;17568 -1;19952 -1;20550 -1;20283 -1;20696 -1;23837 -1;24016 -1;24986 -2;25480 -2;27965 -2;29491 -2;29831 -2;30090 -2;33674 -2;34208 -2;35053 -1;35352 -1;35783 -1;36043 -1;36174 -1;36292 -1;36423 -1;36563 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07716 B09024.175;17166 B09024.176;17568 B09024.177;19952 B09024.178;20550 B09024.179;20283 B09024.180;20696 B09024.181;23837 B09024.182;24016 B09024.183;24986 B09024.184;25480 B09024.185;27965 B09024.186;29491 B09024.187;29831 B09024.188;30090 B09024.189;33674 B09024.190;34208 B09024.191;24986 B09024.192;25480 B09024.193;27965 B09024.194;29491 B09024.195;29831 B09024.196;30090 B09024.197;33674 B09024.198;34208 B09024.199;35053 B09024.200;35352 B09024.201;35783 B09024.202;36043 B09024.203;36174 B09024.204;36292 B09024.205;36423 B09024.206;36563 B09024.207"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07711 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-533577) 33554432, degreeTerms% "07711 1;07715 -1;17341 -1;17568 -1;20414 -1;20550 -1;20491 -1;20696 -1;23956 -1;24016 -1;25362 -2;25480 -2;29203 -2;29491 -2;29999 -2;30090 -2;34026 -2;34208 -2;35250 -1;35352 -1;35998 -1;36043 -1;36251 -1;36292 -1;36491 -1;36563 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07715 B09024.175;17341 B09024.208;17568 B09024.177;20414 B09024.209;20550 B09024.179;20491 B09024.210;20696 B09024.181;23956 B09024.211;24016 B09024.183;25362 B09024.212;25480 B09024.185;29203 B09024.213;29491 B09024.187;29999 B09024.214;30090 B09024.189;34026 B09024.215;34208 B09024.191;25362 B09024.216;25480 B09024.193;29203 B09024.217;29491 B09024.195;29999 B09024.218;30090 B09024.197;34026 B09024.219;34208 B09024.199;35250 B09024.220;35352 B09024.201;35998 B09024.221;36043 B09024.203;36251 B09024.222;36292 B09024.205;36491 B09024.223;36563 B09024.207"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07711 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-88157) 8388608, degreeTerms% "07711 1;07714 -1;18986 -1;19952 -1;20414 -1;20550 -1;23689 -1;23837 -1;23956 -1;24016 -1;27782 -2;27965 -2;29203 -2;29491 -2;33518 -2;33674 -2;34026 -2;34208 -2;35757 -1;35783 -1;35998 -1;36043 -1;36385 -1;36423 -1;36491 -1;36563 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07714 B09024.175;18986 B09024.224;19952 B09024.178;20414 B09024.209;20550 B09024.179;23689 B09024.225;23837 B09024.182;23956 B09024.211;24016 B09024.183;27782 B09024.226;27965 B09024.186;29203 B09024.213;29491 B09024.187;33518 B09024.227;33674 B09024.190;34026 B09024.215;34208 B09024.191;27782 B09024.228;27965 B09024.194;29203 B09024.217;29491 B09024.195;33518 B09024.229;33674 B09024.198;34026 B09024.219;34208 B09024.199;35757 B09024.230;35783 B09024.202;35998 B09024.221;36043 B09024.203;36385 B09024.231;36423 B09024.206;36491 B09024.223;36563 B09024.207"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07711 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-815) 67108864, degreeTerms% "07711 1;07713 -1;20040 -1;20283 -1;20491 -1;20696 -1;23689 -1;23837 -1;23956 -1;24016 -1;29718 -2;29831 -2;29999 -2;30090 -2;33518 -2;33674 -2;34026 -2;34208 -2;36140 -1;36174 -1;36251 -1;36292 -1;36385 -1;36423 -1;36491 -1;36563 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07713 B09024.175;20040 B09024.232;20283 B09024.180;20491 B09024.210;20696 B09024.181;23689 B09024.225;23837 B09024.182;23956 B09024.211;24016 B09024.183;29718 B09024.233;29831 B09024.188;29999 B09024.214;30090 B09024.189;33518 B09024.227;33674 B09024.190;34026 B09024.215;34208 B09024.191;29718 B09024.234;29831 B09024.196;29999 B09024.218;30090 B09024.197;33518 B09024.229;33674 B09024.198;34026 B09024.219;34208 B09024.199;36140 B09024.235;36174 B09024.204;36251 B09024.222;36292 B09024.205;36385 B09024.231;36423 B09024.206;36491 B09024.223;36563 B09024.207"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07711 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-127443) 33554432, degreeTerms% "07711 1;07712 -1;24765 -1;24986 -1;25362 -1;25480 -1;27782 -1;27965 -1;29203 -1;29491 -1;29718 -1;29831 -1;29999 -1;30090 -1;33518 -1;33674 -1;34026 -1;34208 -1;33109 -1;35053 -1;35250 -1;35352 -1;35757 -1;35783 -1;35998 -1;36043 -1;36140 -1;36174 -1;36251 -1;36292 -1;36385 -1;36423 -1;36491 -1;36563 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07712 B09024.236;24765 B09024.237;24986 B09024.184;25362 B09024.212;25480 B09024.185;27782 B09024.226;27965 B09024.186;29203 B09024.213;29491 B09024.187;29718 B09024.233;29831 B09024.188;29999 B09024.214;30090 B09024.189;33518 B09024.227;33674 B09024.190;34026 B09024.215;34208 B09024.191;33109 B09024.238;35053 B09024.200;35250 B09024.220;35352 B09024.201;35757 B09024.230;35783 B09024.202;35998 B09024.221;36043 B09024.203;36140 B09024.235;36174 B09024.204;36251 B09024.222;36292 B09024.205;36385 B09024.231;36423 B09024.206;36491 B09024.223;36563 B09024.207"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-127443) 33554432, degreeTerms% "07711 1;07712 -1;24765 -1;24986 -1;25362 -1;25480 -1;27782 -1;27965 -1;29203 -1;29491 -1;29718 -1;29831 -1;29999 -1;30090 -1;33518 -1;33674 -1;34026 -1;34208 -1;33109 -1;35053 -1;35250 -1;35352 -1;35757 -1;35783 -1;35998 -1;36043 -1;36140 -1;36174 -1;36251 -1;36292 -1;36385 -1;36423 -1;36491 -1;36563 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07717 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-607449) 33554432, degreeTerms% "07717 1;07722 -1;17167 -1;17569 -1;19954 -1;20552 -1;20276 -1;20691 -1;23838 -1;24018 -1;24989 -2;25482 -2;27969 -2;29494 -2;29823 -2;30080 -2;33675 -2;34209 -2;35054 -1;35353 -1;35784 -1;36044 -1;36175 -1;36293 -1;36424 -1;36564 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07722 B09024.175;17167 B09024.176;17569 B09024.177;19954 B09024.178;20552 B09024.179;20276 B09024.180;20691 B09024.181;23838 B09024.182;24018 B09024.183;24989 B09024.184;25482 B09024.185;27969 B09024.186;29494 B09024.187;29823 B09024.239;30080 B09024.189;33675 B09024.190;34209 B09024.191;24989 B09024.192;25482 B09024.193;27969 B09024.194;29494 B09024.195;29823 B09024.240;30080 B09024.197;33675 B09024.198;34209 B09024.199;35054 B09024.200;35353 B09024.201;35784 B09024.202;36044 B09024.203;36175 B09024.204;36293 B09024.205;36424 B09024.206;36564 B09024.207"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09168
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09184

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07717 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1395637) 16777216, degreeTerms% "07717 1;07721 -1;17342 -1;17569 -1;20415 -1;20552 -1;20487 -1;20691 -1;23957 -1;24018 -1;25364 -2;25482 -2;29205 -2;29494 -2;29989 -2;30080 -2;34027 -2;34209 -2;35251 -1;35353 -1;35999 -1;36044 -1;36252 -1;36293 -1;36492 -1;36564 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07721 B09024.175;17342 B09024.208;17569 B09024.177;20415 B09024.209;20552 B09024.179;20487 B09024.210;20691 B09024.181;23957 B09024.211;24018 B09024.183;25364 B09024.212;25482 B09024.185;29205 B09024.213;29494 B09024.187;29989 B09024.214;30080 B09024.189;34027 B09024.215;34209 B09024.191;25364 B09024.216;25482 B09024.193;29205 B09024.217;29494 B09024.195;29989 B09024.218;30080 B09024.197;34027 B09024.219;34209 B09024.199;35251 B09024.220;35353 B09024.201;35999 B09024.221;36044 B09024.203;36252 B09024.241;36293 B09024.205;36492 B09024.223;36564 B09024.207"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07717 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (536265) 67108864, degreeTerms% "07717 1;07720 -1;18991 -1;19954 -1;20415 -1;20552 -1;23690 -1;23838 -1;23957 -1;24018 -1;27785 -2;27969 -2;29205 -2;29494 -2;33519 -2;33675 -2;34027 -2;34209 -2;35758 -1;35784 -1;35999 -1;36044 -1;36386 -1;36424 -1;36492 -1;36564 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07720 B09024.175;18991 B09024.224;19954 B09024.178;20415 B09024.209;20552 B09024.179;23690 B09024.225;23838 B09024.182;23957 B09024.211;24018 B09024.183;27785 B09024.226;27969 B09024.186;29205 B09024.213;29494 B09024.187;33519 B09024.227;33675 B09024.190;34027 B09024.215;34209 B09024.191;27785 B09024.228;27969 B09024.194;29205 B09024.217;29494 B09024.195;33519 B09024.229;33675 B09024.198;34027 B09024.219;34209 B09024.199;35758 B09024.242;35784 B09024.202;35999 B09024.221;36044 B09024.203;36386 B09024.231;36424 B09024.206;36492 B09024.223;36564 B09024.207"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07717 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (169015) 33554432, degreeTerms% "07717 1;07719 -1;20034 -1;20276 -1;20487 -1;20691 -1;23690 -1;23838 -1;23957 -1;24018 -1;29701 -2;29823 -2;29989 -2;30080 -2;33519 -2;33675 -2;34027 -2;34209 -2;36141 -1;36175 -1;36252 -1;36293 -1;36386 -1;36424 -1;36492 -1;36564 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07719 B09024.175;20034 B09024.232;20276 B09024.180;20487 B09024.210;20691 B09024.181;23690 B09024.225;23838 B09024.182;23957 B09024.211;24018 B09024.183;29701 B09024.233;29823 B09024.239;29989 B09024.214;30080 B09024.189;33519 B09024.227;33675 B09024.190;34027 B09024.215;34209 B09024.191;29701 B09024.234;29823 B09024.240;29989 B09024.218;30080 B09024.197;33519 B09024.229;33675 B09024.198;34027 B09024.219;34209 B09024.199;36141 B09024.243;36175 B09024.204;36252 B09024.241;36293 B09024.205;36386 B09024.231;36424 B09024.206;36492 B09024.223;36564 B09024.207"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07717 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (507685) 33554432, degreeTerms% "07717 1;07718 -1;24766 -1;24989 -1;25364 -1;25482 -1;27785 -1;27969 -1;29205 -1;29494 -1;29701 -1;29823 -1;29989 -1;30080 -1;33519 -1;33675 -1;34027 -1;34209 -1;33112 -1;35054 -1;35251 -1;35353 -1;35758 -1;35784 -1;35999 -1;36044 -1;36141 -1;36175 -1;36252 -1;36293 -1;36386 -1;36424 -1;36492 -1;36564 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07718 B09024.236;24766 B09024.237;24989 B09024.184;25364 B09024.212;25482 B09024.185;27785 B09024.226;27969 B09024.186;29205 B09024.213;29494 B09024.187;29701 B09024.233;29823 B09024.239;29989 B09024.214;30080 B09024.189;33519 B09024.227;33675 B09024.190;34027 B09024.215;34209 B09024.191;33112 B09024.238;35054 B09024.200;35251 B09024.220;35353 B09024.201;35758 B09024.242;35784 B09024.202;35999 B09024.221;36044 B09024.203;36141 B09024.243;36175 B09024.204;36252 B09024.241;36293 B09024.205;36386 B09024.231;36424 B09024.206;36492 B09024.223;36564 B09024.207"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (507685) 33554432, degreeTerms% "07717 1;07718 -1;24766 -1;24989 -1;25364 -1;25482 -1;27785 -1;27969 -1;29205 -1;29494 -1;29701 -1;29823 -1;29989 -1;30080 -1;33519 -1;33675 -1;34027 -1;34209 -1;33112 -1;35054 -1;35251 -1;35353 -1;35758 -1;35784 -1;35999 -1;36044 -1;36141 -1;36175 -1;36252 -1;36293 -1;36386 -1;36424 -1;36492 -1;36564 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07723 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-508399) 67108864, degreeTerms% "07723 1;07729 -1;17168 -1;17570 -1;19953 -1;20553 -1;20285 -1;20698 -1;23839 -1;24019 -1;24987 -1;25481 -1;27966 -1;29493 -1;29832 -1;30091 -1;33676 -1;34210 -1;24990 -1;25483 -1;27968 -1;29495 -1;29833 -1;30092 -1;33677 -1;34211 -1;35055 -1;35354 -1;35785 -1;36045 -1;36176 -1;36294 -1;36425 -1;36565 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07729 B09024.175;17168 B09024.176;17570 B09024.177;19953 B09024.178;20553 B09024.179;20285 B09024.180;20698 B09024.181;23839 B09024.182;24019 B09024.183;24987 B09024.184;25481 B09024.185;27966 B09024.186;29493 B09024.187;29832 B09024.239;30091 B09024.189;33676 B09024.190;34210 B09024.191;24990 B09024.192;25483 B09024.193;27968 B09024.194;29495 B09024.195;29833 B09024.196;30092 B09024.197;33677 B09024.198;34211 B09024.199;35055 B09024.200;35354 B09024.201;35785 B09024.202;36045 B09024.203;36176 B09024.204;36294 B09024.205;36425 B09024.206;36565 B09024.207"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07723 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3137701) 67108864, degreeTerms% "07723 1;07728 -1;17343 -1;17570 -1;20416 -1;20553 -1;20492 -1;20698 -1;23958 -1;24019 -1;25363 -1;25481 -1;29204 -1;29493 -1;30000 -1;30091 -1;34028 -1;34210 -1;25365 -1;25483 -1;29206 -1;29495 -1;30001 -1;30092 -1;34029 -1;34211 -1;35252 -1;35354 -1;36000 -1;36045 -1;36253 -1;36294 -1;36493 -1;36565 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07728 B09024.175;17343 B09024.208;17570 B09024.177;20416 B09024.209;20553 B09024.179;20492 B09024.210;20698 B09024.181;23958 B09024.211;24019 B09024.183;25363 B09024.212;25481 B09024.185;29204 B09024.213;29493 B09024.187;30000 B09024.214;30091 B09024.189;34028 B09024.215;34210 B09024.191;25365 B09024.216;25483 B09024.193;29206 B09024.217;29495 B09024.195;30001 B09024.218;30092 B09024.197;34029 B09024.219;34211 B09024.199;35252 B09024.220;35354 B09024.201;36000 B09024.221;36045 B09024.203;36253 B09024.222;36294 B09024.205;36493 B09024.223;36565 B09024.207"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07723 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (1359177) 67108864, degreeTerms% "07723 1;07727 -1;18990 -1;19953 -1;20416 -1;20553 -1;23691 -1;23839 -1;23958 -1;24019 -1;27783 -1;27966 -1;29204 -1;29493 -1;33520 -1;33676 -1;34028 -1;34210 -1;27784 -1;27968 -1;29206 -1;29495 -1;33521 -1;33677 -1;34029 -1;34211 -1;35759 -1;35785 -1;36000 -1;36045 -1;36387 -1;36425 -1;36493 -1;36565 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07727 B09024.175;18990 B09024.224;19953 B09024.178;20416 B09024.209;20553 B09024.179;23691 B09024.225;23839 B09024.182;23958 B09024.211;24019 B09024.183;27783 B09024.226;27966 B09024.186;29204 B09024.213;29493 B09024.187;33520 B09024.227;33676 B09024.190;34028 B09024.215;34210 B09024.191;27784 B09024.228;27968 B09024.194;29206 B09024.217;29495 B09024.195;33521 B09024.229;33677 B09024.198;34029 B09024.219;34211 B09024.199;35759 B09024.242;35785 B09024.202;36000 B09024.221;36045 B09024.203;36387 B09024.231;36425 B09024.206;36493 B09024.223;36565 B09024.207"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07723 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-200485) 4194304, degreeTerms% "07723 1;07726 -1;20041 -1;20285 -1;20492 -1;20698 -1;23691 -1;23839 -1;23958 -1;24019 -1;29710 -1;29832 -1;30000 -1;30091 -1;33520 -1;33676 -1;34028 -1;34210 -1;29719 -1;29833 -1;30001 -1;30092 -1;33521 -1;33677 -1;34029 -1;34211 -1;36142 -1;36176 -1;36253 -1;36294 -1;36387 -1;36425 -1;36493 -1;36565 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07726 B09024.175;20041 B09024.232;20285 B09024.180;20492 B09024.210;20698 B09024.181;23691 B09024.225;23839 B09024.182;23958 B09024.211;24019 B09024.183;29710 B09024.233;29832 B09024.239;30000 B09024.214;30091 B09024.189;33520 B09024.227;33676 B09024.190;34028 B09024.215;34210 B09024.191;29719 B09024.234;29833 B09024.196;30001 B09024.218;30092 B09024.197;33521 B09024.229;33677 B09024.198;34029 B09024.219;34211 B09024.199;36142 B09024.235;36176 B09024.204;36253 B09024.222;36294 B09024.205;36387 B09024.231;36425 B09024.206;36493 B09024.223;36565 B09024.207"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07723 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (254183) 16777216, degreeTerms% "07723 1;07725 -1;24757 -1;24987 -1;25363 -1;25481 -1;27783 -1;27966 -1;29204 -1;29493 -1;29710 -1;29832 -1;30000 -1;30091 -1;33520 -1;33676 -1;34028 -1;34210 -1;33091 -1;35055 -1;35252 -1;35354 -1;35759 -1;35785 -1;36000 -1;36045 -1;36142 -1;36176 -1;36253 -1;36294 -1;36387 -1;36425 -1;36493 -1;36565 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07725 B09024.175;24757 B09024.237;24987 B09024.184;25363 B09024.212;25481 B09024.185;27783 B09024.226;27966 B09024.186;29204 B09024.213;29493 B09024.187;29710 B09024.233;29832 B09024.239;30000 B09024.214;30091 B09024.189;33520 B09024.227;33676 B09024.190;34028 B09024.215;34210 B09024.191;33091 B09024.238;35055 B09024.200;35252 B09024.220;35354 B09024.201;35759 B09024.242;35785 B09024.202;36000 B09024.221;36045 B09024.203;36142 B09024.235;36176 B09024.204;36253 B09024.222;36294 B09024.205;36387 B09024.231;36425 B09024.206;36493 B09024.223;36565 B09024.207"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07723 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-355555) 67108864, degreeTerms% "07723 1;07724 -1;24767 -1;24990 -1;25365 -1;25483 -1;27784 -1;27968 -1;29206 -1;29495 -1;29719 -1;29833 -1;30001 -1;30092 -1;33521 -1;33677 -1;34029 -1;34211 -1;33091 -1;35055 -1;35252 -1;35354 -1;35759 -1;35785 -1;36000 -1;36045 -1;36142 -1;36176 -1;36253 -1;36294 -1;36387 -1;36425 -1;36493 -1;36565 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07724 B09024.175;24767 B09024.244;24990 B09024.192;25365 B09024.216;25483 B09024.193;27784 B09024.228;27968 B09024.194;29206 B09024.217;29495 B09024.195;29719 B09024.234;29833 B09024.196;30001 B09024.218;30092 B09024.197;33521 B09024.229;33677 B09024.198;34029 B09024.219;34211 B09024.199;33091 B09024.238;35055 B09024.200;35252 B09024.220;35354 B09024.201;35759 B09024.242;35785 B09024.202;36000 B09024.221;36045 B09024.203;36142 B09024.235;36176 B09024.204;36253 B09024.222;36294 B09024.205;36387 B09024.231;36425 B09024.206;36493 B09024.223;36565 B09024.207"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07730 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-234363) 8388608, degreeTerms% "07730 1;07735 -1;17170 -1;17571 -1;19955 -1;20554 -1;20286 -1;20699 -1;23840 -1;24020 -1;24991 -2;25484 -2;27970 -2;29496 -2;29834 -2;30094 -2;33678 -2;34213 -2;35056 -1;35356 -1;35788 -1;36049 -1;36179 -1;36298 -1;36429 -1;36566 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07735 B09024.175;17170 B09024.176;17571 B09024.177;19955 B09024.178;20554 B09024.179;20286 B09024.180;20699 B09024.181;23840 B09024.182;24020 B09024.183;24991 B09024.184;25484 B09024.185;27970 B09024.186;29496 B09024.187;29834 B09024.188;30094 B09024.189;33678 B09024.190;34213 B09024.191;24991 B09024.192;25484 B09024.193;27970 B09024.194;29496 B09024.195;29834 B09024.196;30094 B09024.197;33678 B09024.198;34213 B09024.199;35056 B09024.200;35356 B09024.201;35788 B09024.202;36049 B09024.203;36179 B09024.204;36298 B09024.205;36429 B09024.206;36566 B09024.207"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07730 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-310171) 67108864, degreeTerms% "07730 1;07734 -1;17324 -1;17571 -1;20417 -1;20554 -1;20467 -1;20699 -1;23959 -1;24020 -1;25366 -2;25484 -2;29207 -2;29496 -2;30002 -2;30094 -2;34031 -2;34213 -2;35254 -1;35356 -1;36002 -1;36049 -1;36257 -1;36298 -1;36494 -1;36566 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07734 B09024.175;17324 B09024.208;17571 B09024.177;20417 B09024.209;20554 B09024.179;20467 B09024.210;20699 B09024.181;23959 B09024.211;24020 B09024.183;25366 B09024.212;25484 B09024.185;29207 B09024.213;29496 B09024.187;30002 B09024.214;30094 B09024.189;34031 B09024.215;34213 B09024.191;25366 B09024.216;25484 B09024.193;29207 B09024.217;29496 B09024.195;30002 B09024.218;30094 B09024.197;34031 B09024.219;34213 B09024.199;35254 B09024.220;35356 B09024.201;36002 B09024.221;36049 B09024.203;36257 B09024.222;36298 B09024.205;36494 B09024.223;36566 B09024.207"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07730 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (1435849) 67108864, degreeTerms% "07730 1;07733 -1;18987 -1;19955 -1;20417 -1;20554 -1;23692 -1;23840 -1;23959 -1;24020 -1;27783 -2;27970 -2;29207 -2;29496 -2;33522 -2;33678 -2;34031 -2;34213 -2;35759 -1;35788 -1;36002 -1;36049 -1;36391 -1;36429 -1;36494 -1;36566 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07733 B09024.175;18987 B09024.224;19955 B09024.178;20417 B09024.209;20554 B09024.179;23692 B09024.225;23840 B09024.182;23959 B09024.211;24020 B09024.183;27783 B09024.245;27970 B09024.186;29207 B09024.213;29496 B09024.187;33522 B09024.227;33678 B09024.190;34031 B09024.215;34213 B09024.191;27783 B09024.246;27970 B09024.194;29207 B09024.217;29496 B09024.195;33522 B09024.229;33678 B09024.198;34031 B09024.219;34213 B09024.199;35759 B09024.230;35788 B09024.202;36002 B09024.221;36049 B09024.203;36391 B09024.231;36429 B09024.206;36494 B09024.223;36566 B09024.207"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07730 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1903929) 67108864, degreeTerms% "07730 1;07732 -1;20042 -1;20286 -1;20467 -1;20699 -1;23692 -1;23840 -1;23959 -1;24020 -1;29721 -2;29834 -2;30002 -2;30094 -2;33522 -2;33678 -2;34031 -2;34213 -2;36145 -1;36179 -1;36257 -1;36298 -1;36391 -1;36429 -1;36494 -1;36566 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07732 B09024.175;20042 B09024.232;20286 B09024.180;20467 B09024.210;20699 B09024.181;23692 B09024.225;23840 B09024.182;23959 B09024.211;24020 B09024.183;29721 B09024.233;29834 B09024.188;30002 B09024.214;30094 B09024.189;33522 B09024.227;33678 B09024.190;34031 B09024.215;34213 B09024.191;29721 B09024.234;29834 B09024.196;30002 B09024.218;30094 B09024.197;33522 B09024.229;33678 B09024.198;34031 B09024.219;34213 B09024.199;36145 B09024.235;36179 B09024.204;36257 B09024.222;36298 B09024.205;36391 B09024.231;36429 B09024.206;36494 B09024.223;36566 B09024.207"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07730 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (1139959) 67108864, degreeTerms% "07730 1;07731 -1;24769 -1;24991 -1;25366 -1;25484 -1;27783 -1;27970 -1;29207 -1;29496 -1;29721 -1;29834 -1;30002 -1;30094 -1;33522 -1;33678 -1;34031 -1;34213 -1;33111 -1;35056 -1;35254 -1;35356 -1;35759 -1;35788 -1;36002 -1;36049 -1;36145 -1;36179 -1;36257 -1;36298 -1;36391 -1;36429 -1;36494 -1;36566 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07731 B09024.236;24769 B09024.237;24991 B09024.184;25366 B09024.212;25484 B09024.185;27783 B09024.245;27970 B09024.186;29207 B09024.213;29496 B09024.187;29721 B09024.233;29834 B09024.188;30002 B09024.214;30094 B09024.189;33522 B09024.227;33678 B09024.190;34031 B09024.215;34213 B09024.191;33111 B09024.238;35056 B09024.200;35254 B09024.220;35356 B09024.201;35759 B09024.230;35788 B09024.202;36002 B09024.221;36049 B09024.203;36145 B09024.235;36179 B09024.204;36257 B09024.222;36298 B09024.205;36391 B09024.231;36429 B09024.206;36494 B09024.223;36566 B09024.207"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09184
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09200

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07730 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1139959) 67108864, degreeTerms% "07730 1;07731 -1;24769 -1;24991 -1;25366 -1;25484 -1;27783 -1;27970 -1;29207 -1;29496 -1;29721 -1;29834 -1;30002 -1;30094 -1;33522 -1;33678 -1;34031 -1;34213 -1;33111 -1;35056 -1;35254 -1;35356 -1;35759 -1;35788 -1;36002 -1;36049 -1;36145 -1;36179 -1;36257 -1;36298 -1;36391 -1;36429 -1;36494 -1;36566 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07731 B09024.236;24769 B09024.237;24991 B09024.184;25366 B09024.212;25484 B09024.185;27783 B09024.245;27970 B09024.186;29207 B09024.213;29496 B09024.187;29721 B09024.233;29834 B09024.188;30002 B09024.214;30094 B09024.189;33522 B09024.227;33678 B09024.190;34031 B09024.215;34213 B09024.191;33111 B09024.238;35056 B09024.200;35254 B09024.220;35356 B09024.201;35759 B09024.230;35788 B09024.202;36002 B09024.221;36049 B09024.203;36145 B09024.235;36179 B09024.204;36257 B09024.222;36298 B09024.205;36391 B09024.231;36429 B09024.206;36494 B09024.223;36566 B09024.207"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07736 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1420665) 67108864, degreeTerms% "07736 1;07742 -1;17171 -1;17572 -1;19957 -1;20556 -1;20287 -1;20701 -1;23841 -1;24022 -1;24992 -1;25485 -1;27973 -1;29498 -1;29835 -1;30095 -1;33679 -1;34214 -1;24993 -1;25486 -1;27974 -1;29499 -1;29836 -1;30096 -1;33680 -1;34215 -1;35057 -1;35357 -1;35789 -1;36050 -1;36180 -1;36299 -1;36430 -1;36567 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07742 B09024.175;17171 B09024.176;17572 B09024.177;19957 B09024.178;20556 B09024.179;20287 B09024.180;20701 B09024.181;23841 B09024.182;24022 B09024.183;24992 B09024.184;25485 B09024.185;27973 B09024.186;29498 B09024.187;29835 B09024.188;30095 B09024.189;33679 B09024.190;34214 B09024.191;24993 B09024.192;25486 B09024.193;27974 B09024.194;29499 B09024.195;29836 B09024.196;30096 B09024.197;33680 B09024.198;34215 B09024.199;35057 B09024.200;35357 B09024.201;35789 B09024.202;36050 B09024.203;36180 B09024.204;36299 B09024.205;36430 B09024.206;36567 B09024.207"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07736 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-482559) 33554432, degreeTerms% "07736 1;07741 -1;17331 -1;17572 -1;20419 -1;20556 -1;20481 -1;20701 -1;23961 -1;24022 -1;25367 -1;25485 -1;29209 -1;29498 -1;30003 -1;30095 -1;34032 -1;34214 -1;25369 -1;25486 -1;29210 -1;29499 -1;30004 -1;30096 -1;34033 -1;34215 -1;35255 -1;35357 -1;36003 -1;36050 -1;36258 -1;36299 -1;36495 -1;36567 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07741 B09024.175;17331 B09024.208;17572 B09024.177;20419 B09024.209;20556 B09024.179;20481 B09024.210;20701 B09024.181;23961 B09024.211;24022 B09024.183;25367 B09024.212;25485 B09024.185;29209 B09024.213;29498 B09024.187;30003 B09024.214;30095 B09024.189;34032 B09024.215;34214 B09024.191;25369 B09024.216;25486 B09024.193;29210 B09024.217;29499 B09024.195;30004 B09024.218;30096 B09024.197;34033 B09024.219;34215 B09024.199;35255 B09024.220;35357 B09024.201;36003 B09024.221;36050 B09024.203;36258 B09024.222;36299 B09024.205;36495 B09024.223;36567 B09024.207"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07736 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (1425263) 67108864, degreeTerms% "07736 1;07740 -1;18992 -1;19957 -1;20419 -1;20556 -1;23693 -1;23841 -1;23961 -1;24022 -1;27786 -1;27973 -1;29209 -1;29498 -1;33523 -1;33679 -1;34032 -1;34214 -1;27787 -1;27974 -1;29210 -1;29499 -1;33524 -1;33680 -1;34033 -1;34215 -1;35760 -1;35789 -1;36003 -1;36050 -1;36392 -1;36430 -1;36495 -1;36567 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07740 B09024.175;18992 B09024.224;19957 B09024.178;20419 B09024.209;20556 B09024.179;23693 B09024.225;23841 B09024.182;23961 B09024.211;24022 B09024.183;27786 B09024.226;27973 B09024.186;29209 B09024.213;29498 B09024.187;33523 B09024.227;33679 B09024.190;34032 B09024.215;34214 B09024.191;27787 B09024.228;27974 B09024.194;29210 B09024.217;29499 B09024.195;33524 B09024.229;33680 B09024.198;34033 B09024.219;34215 B09024.199;35760 B09024.230;35789 B09024.202;36003 B09024.221;36050 B09024.203;36392 B09024.231;36430 B09024.206;36495 B09024.223;36567 B09024.207"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07736 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-229329) 33554432, degreeTerms% "07736 1;07739 -1;20043 -1;20287 -1;20481 -1;20701 -1;23693 -1;23841 -1;23961 -1;24022 -1;29720 -1;29835 -1;30003 -1;30095 -1;33523 -1;33679 -1;34032 -1;34214 -1;29722 -1;29836 -1;30004 -1;30096 -1;33524 -1;33680 -1;34033 -1;34215 -1;36146 -1;36180 -1;36258 -1;36299 -1;36392 -1;36430 -1;36495 -1;36567 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07739 B09024.175;20043 B09024.232;20287 B09024.180;20481 B09024.210;20701 B09024.181;23693 B09024.225;23841 B09024.182;23961 B09024.211;24022 B09024.183;29720 B09024.233;29835 B09024.188;30003 B09024.214;30095 B09024.189;33523 B09024.227;33679 B09024.190;34032 B09024.215;34214 B09024.191;29722 B09024.234;29836 B09024.196;30004 B09024.218;30096 B09024.197;33524 B09024.229;33680 B09024.198;34033 B09024.219;34215 B09024.199;36146 B09024.235;36180 B09024.204;36258 B09024.222;36299 B09024.205;36392 B09024.231;36430 B09024.206;36495 B09024.223;36567 B09024.207"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07736 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1168895) 33554432, degreeTerms% "07736 1;07738 -1;24768 -1;24992 -1;25367 -1;25485 -1;27786 -1;27973 -1;29209 -1;29498 -1;29720 -1;29835 -1;30003 -1;30095 -1;33523 -1;33679 -1;34032 -1;34214 -1;33099 -1;35057 -1;35255 -1;35357 -1;35760 -1;35789 -1;36003 -1;36050 -1;36146 -1;36180 -1;36258 -1;36299 -1;36392 -1;36430 -1;36495 -1;36567 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07738 B09024.175;24768 B09024.237;24992 B09024.184;25367 B09024.212;25485 B09024.185;27786 B09024.226;27973 B09024.186;29209 B09024.213;29498 B09024.187;29720 B09024.233;29835 B09024.188;30003 B09024.214;30095 B09024.189;33523 B09024.227;33679 B09024.190;34032 B09024.215;34214 B09024.191;33099 B09024.238;35057 B09024.200;35255 B09024.220;35357 B09024.201;35760 B09024.230;35789 B09024.202;36003 B09024.221;36050 B09024.203;36146 B09024.235;36180 B09024.204;36258 B09024.222;36299 B09024.205;36392 B09024.231;36430 B09024.206;36495 B09024.223;36567 B09024.207"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07736 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-122929) 2097152, degreeTerms% "07736 1;07737 -1;24770 -1;24993 -1;25369 -1;25486 -1;27787 -1;27974 -1;29210 -1;29499 -1;29722 -1;29836 -1;30004 -1;30096 -1;33524 -1;33680 -1;34033 -1;34215 -1;33099 -1;35057 -1;35255 -1;35357 -1;35760 -1;35789 -1;36003 -1;36050 -1;36146 -1;36180 -1;36258 -1;36299 -1;36392 -1;36430 -1;36495 -1;36567 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07737 B09024.175;24770 B09024.244;24993 B09024.192;25369 B09024.216;25486 B09024.193;27787 B09024.228;27974 B09024.194;29210 B09024.217;29499 B09024.195;29722 B09024.234;29836 B09024.196;30004 B09024.218;30096 B09024.197;33524 B09024.229;33680 B09024.198;34033 B09024.219;34215 B09024.199;33099 B09024.238;35057 B09024.200;35255 B09024.220;35357 B09024.201;35760 B09024.230;35789 B09024.202;36003 B09024.221;36050 B09024.203;36146 B09024.235;36180 B09024.204;36258 B09024.222;36299 B09024.205;36392 B09024.231;36430 B09024.206;36495 B09024.223;36567 B09024.207"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07743 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (5739) 2097152, degreeTerms% "07743 1;07748 -1;17172 -1;17573 -1;19956 -1;20558 -1;20288 -1;20702 -1;23842 -1;24024 -1;24994 -2;25487 -2;27972 -2;29501 -2;29839 -2;30099 -2;33684 -2;34219 -2;35059 -1;35359 -1;35790 -1;36051 -1;36181 -1;36300 -1;36431 -1;36568 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07748 B09024.175;17172 B09024.176;17573 B09024.177;19956 B09024.178;20558 B09024.179;20288 B09024.180;20702 B09024.181;23842 B09024.182;24024 B09024.183;24994 B09024.184;25487 B09024.185;27972 B09024.186;29501 B09024.187;29839 B09024.188;30099 B09024.189;33684 B09024.190;34219 B09024.191;24994 B09024.192;25487 B09024.193;27972 B09024.194;29501 B09024.195;29839 B09024.196;30099 B09024.197;33684 B09024.198;34219 B09024.199;35059 B09024.200;35359 B09024.201;35790 B09024.202;36051 B09024.203;36181 B09024.204;36300 B09024.205;36431 B09024.206;36568 B09024.207"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07743 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-656259) 33554432, degreeTerms% "07743 1;07747 -1;17344 -1;17573 -1;20421 -1;20558 -1;20493 -1;20702 -1;23963 -1;24024 -1;25370 -2;25487 -2;29212 -2;29501 -2;30007 -2;30099 -2;34037 -2;34219 -2;35257 -1;35359 -1;36004 -1;36051 -1;36259 -1;36300 -1;36496 -1;36568 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07747 B09024.175;17344 B09024.208;17573 B09024.177;20421 B09024.209;20558 B09024.179;20493 B09024.210;20702 B09024.181;23963 B09024.211;24024 B09024.183;25370 B09024.212;25487 B09024.185;29212 B09024.213;29501 B09024.187;30007 B09024.214;30099 B09024.189;34037 B09024.215;34219 B09024.191;25370 B09024.216;25487 B09024.193;29212 B09024.217;29501 B09024.195;30007 B09024.218;30099 B09024.197;34037 B09024.219;34219 B09024.199;35257 B09024.220;35359 B09024.201;36004 B09024.221;36051 B09024.203;36259 B09024.222;36300 B09024.205;36496 B09024.223;36568 B09024.207"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07743 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-142711) 67108864, degreeTerms% "07743 1;07746 -1;18988 -1;19956 -1;20421 -1;20558 -1;23694 -1;23842 -1;23963 -1;24024 -1;27785 -2;27972 -2;29212 -2;29501 -2;33528 -2;33684 -2;34037 -2;34219 -2;35758 -1;35790 -1;36004 -1;36051 -1;36393 -1;36431 -1;36496 -1;36568 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07746 B09024.175;18988 B09024.224;19956 B09024.178;20421 B09024.209;20558 B09024.179;23694 B09024.225;23842 B09024.182;23963 B09024.211;24024 B09024.183;27785 B09024.245;27972 B09024.186;29212 B09024.213;29501 B09024.187;33528 B09024.227;33684 B09024.190;34037 B09024.215;34219 B09024.191;27785 B09024.246;27972 B09024.194;29212 B09024.217;29501 B09024.195;33528 B09024.229;33684 B09024.198;34037 B09024.219;34219 B09024.199;35758 B09024.230;35790 B09024.202;36004 B09024.221;36051 B09024.203;36393 B09024.231;36431 B09024.206;36496 B09024.223;36568 B09024.207"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07743 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (818159) 67108864, degreeTerms% "07743 1;07745 -1;20044 -1;20288 -1;20493 -1;20702 -1;23694 -1;23842 -1;23963 -1;24024 -1;29724 -2;29839 -2;30007 -2;30099 -2;33528 -2;33684 -2;34037 -2;34219 -2;36147 -1;36181 -1;36259 -1;36300 -1;36393 -1;36431 -1;36496 -1;36568 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07745 B09024.175;20044 B09024.232;20288 B09024.180;20493 B09024.210;20702 B09024.181;23694 B09024.225;23842 B09024.182;23963 B09024.211;24024 B09024.183;29724 B09024.233;29839 B09024.188;30007 B09024.214;30099 B09024.189;33528 B09024.227;33684 B09024.190;34037 B09024.215;34219 B09024.191;29724 B09024.234;29839 B09024.196;30007 B09024.218;30099 B09024.197;33528 B09024.229;33684 B09024.198;34037 B09024.219;34219 B09024.199;36147 B09024.235;36181 B09024.204;36259 B09024.222;36300 B09024.205;36393 B09024.231;36431 B09024.206;36496 B09024.223;36568 B09024.207"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07743 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-85621) 33554432, degreeTerms% "07743 1;07744 -1;24772 -1;24994 -1;25370 -1;25487 -1;27785 -1;27972 -1;29212 -1;29501 -1;29724 -1;29839 -1;30007 -1;30099 -1;33528 -1;33684 -1;34037 -1;34219 -1;33110 -1;35059 -1;35257 -1;35359 -1;35758 -1;35790 -1;36004 -1;36051 -1;36147 -1;36181 -1;36259 -1;36300 -1;36393 -1;36431 -1;36496 -1;36568 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07744 B09024.236;24772 B09024.237;24994 B09024.184;25370 B09024.212;25487 B09024.185;27785 B09024.245;27972 B09024.186;29212 B09024.213;29501 B09024.187;29724 B09024.233;29839 B09024.188;30007 B09024.214;30099 B09024.189;33528 B09024.227;33684 B09024.190;34037 B09024.215;34219 B09024.191;33110 B09024.238;35059 B09024.200;35257 B09024.220;35359 B09024.201;35758 B09024.230;35790 B09024.202;36004 B09024.221;36051 B09024.203;36147 B09024.235;36181 B09024.204;36259 B09024.222;36300 B09024.205;36393 B09024.231;36431 B09024.206;36496 B09024.223;36568 B09024.207"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-85621) 33554432, degreeTerms% "07743 1;07744 -1;24772 -1;24994 -1;25370 -1;25487 -1;27785 -1;27972 -1;29212 -1;29501 -1;29724 -1;29839 -1;30007 -1;30099 -1;33528 -1;33684 -1;34037 -1;34219 -1;33110 -1;35059 -1;35257 -1;35359 -1;35758 -1;35790 -1;36004 -1;36051 -1;36147 -1;36181 -1;36259 -1;36300 -1;36393 -1;36431 -1;36496 -1;36568 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07749 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2215653) 67108864, degreeTerms% "07749 1;07754 -1;17173 -1;17574 -1;19965 -1;20567 -1;20275 -1;20690 -1;23844 -1;24026 -1;24996 -2;25499 -2;28003 -2;29524 -2;29820 -2;30079 -2;33685 -2;34220 -2;35060 -1;35360 -1;35791 -1;36052 -1;36182 -1;36301 -1;36432 -1;36569 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07754 B09024.175;17173 B09024.176;17574 B09024.177;19965 B09024.178;20567 B09024.179;20275 B09024.180;20690 B09024.181;23844 B09024.182;24026 B09024.183;24996 B09024.247;25499 B09024.185;28003 B09024.186;29524 B09024.187;29820 B09024.239;30079 B09024.189;33685 B09024.190;34220 B09024.191;24996 B09024.248;25499 B09024.193;28003 B09024.194;29524 B09024.195;29820 B09024.240;30079 B09024.197;33685 B09024.198;34220 B09024.199;35060 B09024.200;35360 B09024.201;35791 B09024.202;36052 B09024.203;36182 B09024.204;36301 B09024.205;36432 B09024.206;36569 B09024.207"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07749 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (1083665) 33554432, degreeTerms% "07749 1;07753 -1;17345 -1;17574 -1;20422 -1;20567 -1;20486 -1;20690 -1;23965 -1;24026 -1;25380 -2;25499 -2;29224 -2;29524 -2;29988 -2;30079 -2;34038 -2;34220 -2;35258 -1;35360 -1;36005 -1;36052 -1;36251 -1;36301 -1;36497 -1;36569 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07753 B09024.175;17345 B09024.208;17574 B09024.177;20422 B09024.209;20567 B09024.179;20486 B09024.210;20690 B09024.181;23965 B09024.211;24026 B09024.183;25380 B09024.212;25499 B09024.185;29224 B09024.213;29524 B09024.187;29988 B09024.214;30079 B09024.189;34038 B09024.215;34220 B09024.191;25380 B09024.216;25499 B09024.193;29224 B09024.217;29524 B09024.195;29988 B09024.218;30079 B09024.197;34038 B09024.219;34220 B09024.199;35258 B09024.220;35360 B09024.201;36005 B09024.221;36052 B09024.203;36251 B09024.241;36301 B09024.205;36497 B09024.223;36569 B09024.207"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07749 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-353485) 67108864, degreeTerms% "07749 1;07752 -1;19013 -1;19965 -1;20422 -1;20567 -1;23697 -1;23844 -1;23965 -1;24026 -1;27804 -2;28003 -2;29224 -2;29524 -2;33529 -2;33685 -2;34038 -2;34220 -2;35761 -1;35791 -1;36005 -1;36052 -1;36394 -1;36432 -1;36497 -1;36569 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07752 B09024.175;19013 B09024.224;19965 B09024.178;20422 B09024.209;20567 B09024.179;23697 B09024.225;23844 B09024.182;23965 B09024.211;24026 B09024.183;27804 B09024.226;28003 B09024.186;29224 B09024.213;29524 B09024.187;33529 B09024.227;33685 B09024.190;34038 B09024.215;34220 B09024.191;27804 B09024.228;28003 B09024.194;29224 B09024.217;29524 B09024.195;33529 B09024.229;33685 B09024.198;34038 B09024.219;34220 B09024.199;35761 B09024.242;35791 B09024.202;36005 B09024.221;36052 B09024.203;36394 B09024.231;36432 B09024.206;36497 B09024.223;36569 B09024.207"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09200
end
