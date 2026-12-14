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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayDegreeMaskMoves.Rows11904
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885
public import ENReplay.Keys.P019
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P042
public import ENReplay.Keys.P044
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P057
public import ENReplay.Keys.P061
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows12032

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09904 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2186041) 67108864, degreeTerms% "09904 1;09907 -1;22256 -1;24950 -1;27748 -1;28739 -1;28339 -1;28813 -1;31428 -1;31561 -1;23712 -1;32746 -1;33199 -1;37150 -1;38463 -1;38565 -1;39212 -1;39381 -1;28703 -1;34976 -1;38519 -1;38637 -1;37280 -1;37416 -1;39469 -1;39651 -1;33556 -1;39309 -1;40390 -1;41522 -1;41576 -1;41625 -1;41707 -1;41812 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09907 B11904.82;22256 B11904.139;24950 B11904.87;27748 B11904.117;28739 B11904.88;28339 B11904.132;28813 B11904.89;31428 B11904.118;31561 B11904.90;23712 B11904.140;32746 B11904.95;33199 B11904.121;37150 B11904.96;38463 B11904.134;38565 B11904.97;39212 B11904.122;39381 B11904.98;28703 B11904.141;34976 B11904.103;38519 B11904.125;38637 B11904.104;37280 B11904.136;37416 B11904.146;39469 B11904.126;39651 B11904.106;33556 B11904.142;39309 B11904.111;40390 B11904.129;41522 B11904.112;41576 B11904.138;41625 B11904.113;41707 B11904.130;41812 B11904.114"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09904 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1099837) 67108864, degreeTerms% "09904 1;09906 -1;22709 -1;27555 -1;27847 -1;29765 -1;32165 -1;32379 -1;33343 -1;33607 -1;23712 -1;32746 -1;33199 -1;37150 -1;38463 -1;38565 -1;39212 -1;39381 -1;31376 -1;38796 -1;39123 -1;40923 -1;40971 -1;41034 -1;41209 -1;41300 -1;33556 -1;39309 -1;40390 -1;41522 -1;41576 -1;41625 -1;41707 -1;41812 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09906 B11904.82;22709 B11904.143;27555 B11904.91;27847 B11904.119;29765 B11904.92;32165 B11904.133;32379 B11904.93;33343 B11904.120;33607 B11904.94;23712 B11904.140;32746 B11904.95;33199 B11904.121;37150 B11904.96;38463 B11904.134;38565 B11904.97;39212 B11904.122;39381 B11904.98;31376 B11904.144;38796 B11904.107;39123 B11904.127;40923 B11904.108;40971 B11904.137;41034 B11904.109;41209 B11904.128;41300 B11904.110;33556 B11904.142;39309 B11904.111;40390 B11904.129;41522 B11904.112;41576 B11904.138;41625 B11904.113;41707 B11904.130;41812 B11904.114"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09904 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-510275) 16777216, degreeTerms% "09904 1;09905 -1;26012 -1;27662 -1;32237 -1;32444 -1;29127 -1;29840 -1;33404 -1;33704 -1;28703 -1;34976 -1;38519 -1;38637 -1;37280 -1;37416 -1;39469 -1;39651 -1;31376 -1;38796 -1;39123 -1;40923 -1;40971 -1;41034 -1;41209 -1;41300 -1;33556 -1;39309 -1;40390 -1;41522 -1;41576 -1;41625 -1;41707 -1;41812 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09905 B11904.82;26012 B11904.145;27662 B11904.99;32237 B11904.123;32444 B11904.100;29127 B11904.135;29840 B11904.101;33404 B11904.124;33704 B11904.102;28703 B11904.141;34976 B11904.103;38519 B11904.125;38637 B11904.104;37280 B11904.136;37416 B11904.146;39469 B11904.126;39651 B11904.106;31376 B11904.144;38796 B11904.107;39123 B11904.127;40923 B11904.108;40971 B11904.137;41034 B11904.109;41209 B11904.128;41300 B11904.110;33556 B11904.142;39309 B11904.111;40390 B11904.129;41522 B11904.112;41576 B11904.138;41625 B11904.113;41707 B11904.130;41812 B11904.114"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09911 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (284437) 67108864, degreeTerms% "09911 1;09917 -1;18316 -1;20252 -1;20291 -1;21206 -1;24951 -1;28740 -1;28806 -1;31562 -1;27558 -1;29768 -1;32382 -1;33609 -1;32750 -1;37152 -1;38566 -1;39382 -1;27638 -1;32430 -1;29824 -1;33687 -1;34970 -1;38631 -1;37408 -1;39642 -1;38802 -1;40925 -1;41026 -1;41301 -1;39312 -1;41523 -1;41618 -1;41813 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09917 B11904.82;18316 B11904.83;20252 B11904.84;20291 B11904.85;21206 B11904.86;24951 B11904.87;28740 B11904.88;28806 B11904.89;31562 B11904.90;27558 B11904.91;29768 B11904.92;32382 B11904.93;33609 B11904.94;32750 B11904.95;37152 B11904.96;38566 B11904.97;39382 B11904.98;27638 B11904.99;32430 B11904.100;29824 B11904.152;33687 B11904.102;34970 B11904.103;38631 B11904.104;37408 B11904.146;39642 B11904.106;38802 B11904.107;40925 B11904.108;41026 B11904.109;41301 B11904.110;39312 B11904.111;41523 B11904.112;41618 B11904.113;41813 B11904.114"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09911 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-343903) 67108864, degreeTerms% "09911 1;09916 -1;19089 -1;20252 -1;21116 -1;21206 -1;27749 -1;28740 -1;31429 -1;31562 -1;27851 -1;29768 -1;33345 -1;33609 -1;33205 -1;37152 -1;39213 -1;39382 -1;32222 -1;32430 -1;33387 -1;33687 -1;38512 -1;38631 -1;39460 -1;39642 -1;39132 -1;40925 -1;41210 -1;41301 -1;40396 -1;41523 -1;41708 -1;41813 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09916 B11904.82;19089 B11904.115;20252 B11904.84;21116 B11904.116;21206 B11904.86;27749 B11904.117;28740 B11904.88;31429 B11904.118;31562 B11904.90;27851 B11904.119;29768 B11904.92;33345 B11904.120;33609 B11904.94;33205 B11904.121;37152 B11904.96;39213 B11904.122;39382 B11904.98;32222 B11904.123;32430 B11904.100;33387 B11904.124;33687 B11904.102;38512 B11904.125;38631 B11904.104;39460 B11904.126;39642 B11904.106;39132 B11904.127;40925 B11904.108;41210 B11904.128;41301 B11904.110;40396 B11904.129;41523 B11904.112;41708 B11904.130;41813 B11904.114"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09911 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (65385) 4194304, degreeTerms% "09911 1;09915 -1;19541 -1;20291 -1;21116 -1;21206 -1;28332 -1;28806 -1;31429 -1;31562 -1;32167 -1;32382 -1;33345 -1;33609 -1;38464 -1;38566 -1;39213 -1;39382 -1;29112 -1;29824 -1;33387 -1;33687 -1;37263 -1;37408 -1;39460 -1;39642 -1;40963 -1;41026 -1;41210 -1;41301 -1;41569 -1;41618 -1;41708 -1;41813 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09915 B11904.82;19541 B11904.131;20291 B11904.85;21116 B11904.116;21206 B11904.86;28332 B11904.132;28806 B11904.89;31429 B11904.118;31562 B11904.90;32167 B11904.133;32382 B11904.93;33345 B11904.120;33609 B11904.94;38464 B11904.134;38566 B11904.97;39213 B11904.122;39382 B11904.98;29112 B11904.135;29824 B11904.152;33387 B11904.124;33687 B11904.102;37263 B11904.136;37408 B11904.146;39460 B11904.126;39642 B11904.106;40963 B11904.137;41026 B11904.109;41210 B11904.128;41301 B11904.110;41569 B11904.138;41618 B11904.113;41708 B11904.130;41813 B11904.114"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09911 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-195) 16384, degreeTerms% "09911 1;09914 -1;22259 -1;24951 -1;27749 -1;28740 -1;28332 -1;28806 -1;31429 -1;31562 -1;23715 -1;32750 -1;33205 -1;37152 -1;38464 -1;38566 -1;39213 -1;39382 -1;28691 -1;34970 -1;38512 -1;38631 -1;37263 -1;37408 -1;39460 -1;39642 -1;33559 -1;39312 -1;40396 -1;41523 -1;41569 -1;41618 -1;41708 -1;41813 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09914 B11904.82;22259 B11904.139;24951 B11904.87;27749 B11904.117;28740 B11904.88;28332 B11904.132;28806 B11904.89;31429 B11904.118;31562 B11904.90;23715 B11904.140;32750 B11904.95;33205 B11904.121;37152 B11904.96;38464 B11904.134;38566 B11904.97;39213 B11904.122;39382 B11904.98;28691 B11904.141;34970 B11904.103;38512 B11904.125;38631 B11904.104;37263 B11904.136;37408 B11904.146;39460 B11904.126;39642 B11904.106;33559 B11904.142;39312 B11904.111;40396 B11904.129;41523 B11904.112;41569 B11904.138;41618 B11904.113;41708 B11904.130;41813 B11904.114"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09911 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (317653) 67108864, degreeTerms% "09911 1;09913 -1;22716 -1;27558 -1;27851 -1;29768 -1;32167 -1;32382 -1;33345 -1;33609 -1;23715 -1;32750 -1;33205 -1;37152 -1;38464 -1;38566 -1;39213 -1;39382 -1;31378 -1;38802 -1;39132 -1;40925 -1;40963 -1;41026 -1;41210 -1;41301 -1;33559 -1;39312 -1;40396 -1;41523 -1;41569 -1;41618 -1;41708 -1;41813 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09913 B11904.82;22716 B11904.143;27558 B11904.91;27851 B11904.119;29768 B11904.92;32167 B11904.133;32382 B11904.93;33345 B11904.120;33609 B11904.94;23715 B11904.140;32750 B11904.95;33205 B11904.121;37152 B11904.96;38464 B11904.134;38566 B11904.97;39213 B11904.122;39382 B11904.98;31378 B11904.149;38802 B11904.107;39132 B11904.127;40925 B11904.108;40963 B11904.137;41026 B11904.109;41210 B11904.128;41301 B11904.110;33559 B11904.142;39312 B11904.111;40396 B11904.129;41523 B11904.112;41569 B11904.138;41618 B11904.113;41708 B11904.130;41813 B11904.114"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09911 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1693391) 67108864, degreeTerms% "09911 1;09912 -1;25986 -1;27638 -1;32222 -1;32430 -1;29112 -1;29824 -1;33387 -1;33687 -1;28691 -1;34970 -1;38512 -1;38631 -1;37263 -1;37408 -1;39460 -1;39642 -1;31378 -1;38802 -1;39132 -1;40925 -1;40963 -1;41026 -1;41210 -1;41301 -1;33559 -1;39312 -1;40396 -1;41523 -1;41569 -1;41618 -1;41708 -1;41813 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09912 B11904.82;25986 B11904.145;27638 B11904.99;32222 B11904.123;32430 B11904.100;29112 B11904.135;29824 B11904.152;33387 B11904.124;33687 B11904.102;28691 B11904.141;34970 B11904.103;38512 B11904.125;38631 B11904.104;37263 B11904.136;37408 B11904.146;39460 B11904.126;39642 B11904.106;31378 B11904.149;38802 B11904.107;39132 B11904.127;40925 B11904.108;40963 B11904.137;41026 B11904.109;41210 B11904.128;41301 B11904.110;33559 B11904.142;39312 B11904.111;40396 B11904.129;41523 B11904.112;41569 B11904.138;41618 B11904.113;41708 B11904.130;41813 B11904.114"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09918 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1163067) 16777216, degreeTerms% "09918 1;09924 -1;18318 -1;20253 -1;20301 -1;21207 -1;24953 -1;28741 -1;28817 -1;31563 -1;27562 -1;29769 -1;32383 -1;33611 -1;32722 -1;37153 -1;38567 -1;39384 -1;27668 -1;32448 -1;29844 -1;33710 -1;34979 -1;38641 -1;37420 -1;39658 -1;38800 -1;40927 -1;41040 -1;41306 -1;39292 -1;41526 -1;41629 -1;41814 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09924 B11904.82;18318 B11904.83;20253 B11904.84;20301 B11904.85;21207 B11904.86;24953 B11904.87;28741 B11904.88;28817 B11904.89;31563 B11904.90;27562 B11904.91;29769 B11904.92;32383 B11904.93;33611 B11904.94;32722 B11904.95;37153 B11904.96;38567 B11904.97;39384 B11904.98;27668 B11904.99;32448 B11904.100;29844 B11904.101;33710 B11904.102;34979 B11904.103;38641 B11904.104;37420 B11904.146;39658 B11904.106;38800 B11904.107;40927 B11904.108;41040 B11904.109;41306 B11904.110;39292 B11904.111;41526 B11904.112;41629 B11904.113;41814 B11904.114"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09918 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-4599595) 67108864, degreeTerms% "09918 1;09923 -1;19066 -1;20253 -1;21110 -1;21207 -1;27733 -1;28741 -1;31430 -1;31563 -1;27826 -1;29769 -1;33347 -1;33611 -1;33165 -1;37153 -1;39215 -1;39384 -1;32242 -1;32448 -1;33410 -1;33710 -1;38498 -1;38641 -1;39476 -1;39658 -1;39126 -1;40927 -1;41215 -1;41306 -1;40368 -1;41526 -1;41709 -1;41814 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09923 B11904.82;19066 B11904.115;20253 B11904.84;21110 B11904.150;21207 B11904.86;27733 B11904.154;28741 B11904.88;31430 B11904.118;31563 B11904.90;27826 B11904.119;29769 B11904.92;33347 B11904.120;33611 B11904.94;33165 B11904.121;37153 B11904.96;39215 B11904.122;39384 B11904.98;32242 B11904.123;32448 B11904.100;33410 B11904.124;33710 B11904.102;38498 B11904.155;38641 B11904.104;39476 B11904.126;39658 B11904.106;39126 B11904.127;40927 B11904.108;41215 B11904.128;41306 B11904.110;40368 B11904.129;41526 B11904.112;41709 B11904.130;41814 B11904.114"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09918 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2594419) 33554432, degreeTerms% "09918 1;09922 -1;19545 -1;20301 -1;21110 -1;21207 -1;28343 -1;28817 -1;31430 -1;31563 -1;32168 -1;32383 -1;33347 -1;33611 -1;38465 -1;38567 -1;39215 -1;39384 -1;29130 -1;29844 -1;33410 -1;33710 -1;37285 -1;37420 -1;39476 -1;39658 -1;40975 -1;41040 -1;41215 -1;41306 -1;41580 -1;41629 -1;41709 -1;41814 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09922 B11904.82;19545 B11904.131;20301 B11904.85;21110 B11904.150;21207 B11904.86;28343 B11904.132;28817 B11904.89;31430 B11904.118;31563 B11904.90;32168 B11904.133;32383 B11904.93;33347 B11904.120;33611 B11904.94;38465 B11904.134;38567 B11904.97;39215 B11904.122;39384 B11904.98;29130 B11904.135;29844 B11904.101;33410 B11904.124;33710 B11904.102;37285 B11904.136;37420 B11904.146;39476 B11904.126;39658 B11904.106;40975 B11904.148;41040 B11904.109;41215 B11904.128;41306 B11904.110;41580 B11904.138;41629 B11904.113;41709 B11904.130;41814 B11904.114"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09918 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1024483) 16777216, degreeTerms% "09918 1;09921 -1;22238 -1;24953 -1;27733 -1;28741 -1;28343 -1;28817 -1;31430 -1;31563 -1;23699 -1;32722 -1;33165 -1;37153 -1;38465 -1;38567 -1;39215 -1;39384 -1;28670 -1;34979 -1;38498 -1;38641 -1;37285 -1;37420 -1;39476 -1;39658 -1;33532 -1;39292 -1;40368 -1;41526 -1;41580 -1;41629 -1;41709 -1;41814 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09921 B11904.82;22238 B11904.139;24953 B11904.87;27733 B11904.154;28741 B11904.88;28343 B11904.132;28817 B11904.89;31430 B11904.118;31563 B11904.90;23699 B11904.140;32722 B11904.95;33165 B11904.121;37153 B11904.96;38465 B11904.134;38567 B11904.97;39215 B11904.122;39384 B11904.98;28670 B11904.141;34979 B11904.103;38498 B11904.155;38641 B11904.104;37285 B11904.136;37420 B11904.146;39476 B11904.126;39658 B11904.106;33532 B11904.142;39292 B11904.111;40368 B11904.129;41526 B11904.112;41580 B11904.138;41629 B11904.113;41709 B11904.130;41814 B11904.114"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09918 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-5539081) 67108864, degreeTerms% "09918 1;09920 -1;22713 -1;27562 -1;27826 -1;29769 -1;32168 -1;32383 -1;33347 -1;33611 -1;23699 -1;32722 -1;33165 -1;37153 -1;38465 -1;38567 -1;39215 -1;39384 -1;31379 -1;38800 -1;39126 -1;40927 -1;40975 -1;41040 -1;41215 -1;41306 -1;33532 -1;39292 -1;40368 -1;41526 -1;41580 -1;41629 -1;41709 -1;41814 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09920 B11904.82;22713 B11904.143;27562 B11904.91;27826 B11904.119;29769 B11904.92;32168 B11904.133;32383 B11904.93;33347 B11904.120;33611 B11904.94;23699 B11904.140;32722 B11904.95;33165 B11904.121;37153 B11904.96;38465 B11904.134;38567 B11904.97;39215 B11904.122;39384 B11904.98;31379 B11904.144;38800 B11904.107;39126 B11904.127;40927 B11904.108;40975 B11904.148;41040 B11904.109;41215 B11904.128;41306 B11904.110;33532 B11904.142;39292 B11904.111;40368 B11904.129;41526 B11904.112;41580 B11904.138;41629 B11904.113;41709 B11904.130;41814 B11904.114"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09918 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-665923) 8388608, degreeTerms% "09918 1;09919 -1;26015 -1;27668 -1;32242 -1;32448 -1;29130 -1;29844 -1;33410 -1;33710 -1;28670 -1;34979 -1;38498 -1;38641 -1;37285 -1;37420 -1;39476 -1;39658 -1;31379 -1;38800 -1;39126 -1;40927 -1;40975 -1;41040 -1;41215 -1;41306 -1;33532 -1;39292 -1;40368 -1;41526 -1;41580 -1;41629 -1;41709 -1;41814 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09919 B11904.82;26015 B11904.145;27668 B11904.99;32242 B11904.123;32448 B11904.100;29130 B11904.135;29844 B11904.101;33410 B11904.124;33710 B11904.102;28670 B11904.141;34979 B11904.103;38498 B11904.155;38641 B11904.104;37285 B11904.136;37420 B11904.146;39476 B11904.126;39658 B11904.106;31379 B11904.144;38800 B11904.107;39126 B11904.127;40927 B11904.108;40975 B11904.148;41040 B11904.109;41215 B11904.128;41306 B11904.110;33532 B11904.142;39292 B11904.111;40368 B11904.129;41526 B11904.112;41580 B11904.138;41629 B11904.113;41709 B11904.130;41814 B11904.114"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09925 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1233279) 33554432, degreeTerms% "09925 1;09931 -1;18319 -1;20254 -1;20302 -1;21208 -1;24956 -1;28743 -1;28818 -1;31564 -1;27563 -1;29771 -1;32384 -1;33612 -1;32752 -1;37155 -1;38568 -1;39385 -1;27664 -1;32447 -1;29843 -1;33709 -1;34980 -1;38642 -1;37421 -1;39659 -1;38805 -1;40928 -1;41041 -1;41307 -1;39316 -1;41527 -1;41630 -1;41815 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09931 B11904.82;18319 B11904.83;20254 B11904.84;20302 B11904.85;21208 B11904.86;24956 B11904.87;28743 B11904.88;28818 B11904.89;31564 B11904.90;27563 B11904.91;29771 B11904.92;32384 B11904.93;33612 B11904.94;32752 B11904.95;37155 B11904.96;38568 B11904.97;39385 B11904.98;27664 B11904.99;32447 B11904.100;29843 B11904.101;33709 B11904.102;34980 B11904.103;38642 B11904.104;37421 B11904.146;39659 B11904.106;38805 B11904.107;40928 B11904.108;41041 B11904.109;41307 B11904.110;39316 B11904.111;41527 B11904.112;41630 B11904.113;41815 B11904.114"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12032
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12048

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09925 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3601313) 67108864, degreeTerms% "09925 1;09930 -1;19073 -1;20254 -1;21118 -1;21208 -1;27741 -1;28743 -1;31432 -1;31564 -1;27834 -1;29771 -1;33348 -1;33612 -1;33203 -1;37155 -1;39216 -1;39385 -1;32240 -1;32447 -1;33409 -1;33709 -1;38523 -1;38642 -1;39477 -1;39659 -1;39129 -1;40928 -1;41216 -1;41307 -1;40393 -1;41527 -1;41710 -1;41815 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09930 B11904.82;19073 B11904.115;20254 B11904.84;21118 B11904.116;21208 B11904.86;27741 B11904.154;28743 B11904.88;31432 B11904.118;31564 B11904.90;27834 B11904.119;29771 B11904.92;33348 B11904.120;33612 B11904.94;33203 B11904.121;37155 B11904.96;39216 B11904.122;39385 B11904.98;32240 B11904.123;32447 B11904.100;33409 B11904.124;33709 B11904.102;38523 B11904.125;38642 B11904.104;39477 B11904.126;39659 B11904.106;39129 B11904.127;40928 B11904.108;41216 B11904.128;41307 B11904.110;40393 B11904.129;41527 B11904.112;41710 B11904.130;41815 B11904.114"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09925 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2074035) 33554432, degreeTerms% "09925 1;09929 -1;19546 -1;20302 -1;21118 -1;21208 -1;28344 -1;28818 -1;31432 -1;31564 -1;32169 -1;32384 -1;33348 -1;33612 -1;38466 -1;38568 -1;39216 -1;39385 -1;29128 -1;29843 -1;33409 -1;33709 -1;37287 -1;37421 -1;39477 -1;39659 -1;40975 -1;41041 -1;41216 -1;41307 -1;41581 -1;41630 -1;41710 -1;41815 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09929 B11904.82;19546 B11904.131;20302 B11904.85;21118 B11904.116;21208 B11904.86;28344 B11904.132;28818 B11904.89;31432 B11904.118;31564 B11904.90;32169 B11904.133;32384 B11904.93;33348 B11904.120;33612 B11904.94;38466 B11904.134;38568 B11904.97;39216 B11904.122;39385 B11904.98;29128 B11904.135;29843 B11904.101;33409 B11904.124;33709 B11904.102;37287 B11904.136;37421 B11904.146;39477 B11904.126;39659 B11904.106;40975 B11904.137;41041 B11904.109;41216 B11904.128;41307 B11904.110;41581 B11904.138;41630 B11904.113;41710 B11904.130;41815 B11904.114"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09925 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-5801141) 67108864, degreeTerms% "09925 1;09928 -1;22260 -1;24956 -1;27741 -1;28743 -1;28344 -1;28818 -1;31432 -1;31564 -1;23716 -1;32752 -1;33203 -1;37155 -1;38466 -1;38568 -1;39216 -1;39385 -1;28696 -1;34980 -1;38523 -1;38642 -1;37287 -1;37421 -1;39477 -1;39659 -1;33560 -1;39316 -1;40393 -1;41527 -1;41581 -1;41630 -1;41710 -1;41815 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09928 B11904.82;22260 B11904.139;24956 B11904.87;27741 B11904.154;28743 B11904.88;28344 B11904.132;28818 B11904.89;31432 B11904.118;31564 B11904.90;23716 B11904.140;32752 B11904.95;33203 B11904.121;37155 B11904.96;38466 B11904.134;38568 B11904.97;39216 B11904.122;39385 B11904.98;28696 B11904.141;34980 B11904.103;38523 B11904.125;38642 B11904.104;37287 B11904.136;37421 B11904.146;39477 B11904.126;39659 B11904.106;33560 B11904.142;39316 B11904.111;40393 B11904.129;41527 B11904.112;41581 B11904.138;41630 B11904.113;41710 B11904.130;41815 B11904.114"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09925 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3211033) 67108864, degreeTerms% "09925 1;09927 -1;22717 -1;27563 -1;27834 -1;29771 -1;32169 -1;32384 -1;33348 -1;33612 -1;23716 -1;32752 -1;33203 -1;37155 -1;38466 -1;38568 -1;39216 -1;39385 -1;31379 -1;38805 -1;39129 -1;40928 -1;40975 -1;41041 -1;41216 -1;41307 -1;33560 -1;39316 -1;40393 -1;41527 -1;41581 -1;41630 -1;41710 -1;41815 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09927 B11904.82;22717 B11904.143;27563 B11904.91;27834 B11904.119;29771 B11904.92;32169 B11904.133;32384 B11904.93;33348 B11904.120;33612 B11904.94;23716 B11904.140;32752 B11904.95;33203 B11904.121;37155 B11904.96;38466 B11904.134;38568 B11904.97;39216 B11904.122;39385 B11904.98;31379 B11904.149;38805 B11904.107;39129 B11904.127;40928 B11904.108;40975 B11904.137;41041 B11904.109;41216 B11904.128;41307 B11904.110;33560 B11904.142;39316 B11904.111;40393 B11904.129;41527 B11904.112;41581 B11904.138;41630 B11904.113;41710 B11904.130;41815 B11904.114"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09925 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3275145) 33554432, degreeTerms% "09925 1;09926 -1;25994 -1;27664 -1;32240 -1;32447 -1;29128 -1;29843 -1;33409 -1;33709 -1;28696 -1;34980 -1;38523 -1;38642 -1;37287 -1;37421 -1;39477 -1;39659 -1;31379 -1;38805 -1;39129 -1;40928 -1;40975 -1;41041 -1;41216 -1;41307 -1;33560 -1;39316 -1;40393 -1;41527 -1;41581 -1;41630 -1;41710 -1;41815 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09926 B11904.82;25994 B11904.145;27664 B11904.99;32240 B11904.123;32447 B11904.100;29128 B11904.135;29843 B11904.101;33409 B11904.124;33709 B11904.102;28696 B11904.141;34980 B11904.103;38523 B11904.125;38642 B11904.104;37287 B11904.136;37421 B11904.146;39477 B11904.126;39659 B11904.106;31379 B11904.149;38805 B11904.107;39129 B11904.127;40928 B11904.108;40975 B11904.137;41041 B11904.109;41216 B11904.128;41307 B11904.110;33560 B11904.142;39316 B11904.111;40393 B11904.129;41527 B11904.112;41581 B11904.138;41630 B11904.113;41710 B11904.130;41815 B11904.114"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09932 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3525393) 67108864, degreeTerms% "09932 1;09938 -1;18320 -1;20255 -1;20298 -1;21209 -1;24954 -1;28744 -1;28814 -1;31565 -1;27564 -1;29774 -1;32387 -1;33615 -1;32739 -1;37157 -1;38572 -1;39389 -1;27666 -1;32445 -1;29841 -1;33706 -1;34978 -1;38638 -1;37417 -1;39653 -1;38801 -1;40932 -1;41038 -1;41308 -1;39301 -1;41528 -1;41627 -1;41816 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09938 B11904.82;18320 B11904.83;20255 B11904.84;20298 B11904.85;21209 B11904.86;24954 B11904.87;28744 B11904.88;28814 B11904.89;31565 B11904.90;27564 B11904.91;29774 B11904.92;32387 B11904.93;33615 B11904.94;32739 B11904.95;37157 B11904.96;38572 B11904.97;39389 B11904.98;27666 B11904.99;32445 B11904.100;29841 B11904.152;33706 B11904.102;34978 B11904.103;38638 B11904.104;37417 B11904.146;39653 B11904.106;38801 B11904.107;40932 B11904.108;41038 B11904.109;41308 B11904.110;39301 B11904.111;41528 B11904.112;41627 B11904.113;41816 B11904.114"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09932 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3993039) 67108864, degreeTerms% "09932 1;09937 -1;19090 -1;20255 -1;21119 -1;21209 -1;27750 -1;28744 -1;31433 -1;31565 -1;27852 -1;29774 -1;33351 -1;33615 -1;33192 -1;37157 -1;39220 -1;39389 -1;32238 -1;32445 -1;33406 -1;33706 -1;38520 -1;38638 -1;39471 -1;39653 -1;39128 -1;40932 -1;41217 -1;41308 -1;40385 -1;41528 -1;41711 -1;41816 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09937 B11904.82;19090 B11904.115;20255 B11904.84;21119 B11904.116;21209 B11904.86;27750 B11904.117;28744 B11904.88;31433 B11904.118;31565 B11904.90;27852 B11904.119;29774 B11904.92;33351 B11904.120;33615 B11904.94;33192 B11904.121;37157 B11904.96;39220 B11904.122;39389 B11904.98;32238 B11904.123;32445 B11904.100;33406 B11904.124;33706 B11904.102;38520 B11904.125;38638 B11904.104;39471 B11904.126;39653 B11904.106;39128 B11904.127;40932 B11904.108;41217 B11904.128;41308 B11904.110;40385 B11904.129;41528 B11904.112;41711 B11904.130;41816 B11904.114"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09932 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2023901) 67108864, degreeTerms% "09932 1;09936 -1;19511 -1;20298 -1;21119 -1;21209 -1;28340 -1;28814 -1;31433 -1;31565 -1;32172 -1;32387 -1;33351 -1;33615 -1;38468 -1;38572 -1;39220 -1;39389 -1;29088 -1;29841 -1;33406 -1;33706 -1;37281 -1;37417 -1;39471 -1;39653 -1;40973 -1;41038 -1;41217 -1;41308 -1;41578 -1;41627 -1;41711 -1;41816 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09936 B11904.82;19511 B11904.131;20298 B11904.85;21119 B11904.116;21209 B11904.86;28340 B11904.132;28814 B11904.89;31433 B11904.118;31565 B11904.90;32172 B11904.133;32387 B11904.93;33351 B11904.120;33615 B11904.94;38468 B11904.134;38572 B11904.97;39220 B11904.122;39389 B11904.98;29088 B11904.135;29841 B11904.152;33406 B11904.124;33706 B11904.102;37281 B11904.136;37417 B11904.146;39471 B11904.126;39653 B11904.106;40973 B11904.137;41038 B11904.109;41217 B11904.128;41308 B11904.110;41578 B11904.138;41627 B11904.113;41711 B11904.130;41816 B11904.114"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09932 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-562467) 33554432, degreeTerms% "09932 1;09935 -1;22245 -1;24954 -1;27750 -1;28744 -1;28340 -1;28814 -1;31433 -1;31565 -1;23706 -1;32739 -1;33192 -1;37157 -1;38468 -1;38572 -1;39220 -1;39389 -1;28678 -1;34978 -1;38520 -1;38638 -1;37281 -1;37417 -1;39471 -1;39653 -1;33549 -1;39301 -1;40385 -1;41528 -1;41578 -1;41627 -1;41711 -1;41816 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09935 B11904.82;22245 B11904.139;24954 B11904.87;27750 B11904.117;28744 B11904.88;28340 B11904.132;28814 B11904.89;31433 B11904.118;31565 B11904.90;23706 B11904.140;32739 B11904.95;33192 B11904.121;37157 B11904.96;38468 B11904.134;38572 B11904.97;39220 B11904.122;39389 B11904.98;28678 B11904.141;34978 B11904.103;38520 B11904.125;38638 B11904.104;37281 B11904.136;37417 B11904.146;39471 B11904.126;39653 B11904.106;33549 B11904.142;39301 B11904.111;40385 B11904.129;41528 B11904.112;41578 B11904.138;41627 B11904.113;41711 B11904.130;41816 B11904.114"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09932 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-362861) 8388608, degreeTerms% "09932 1;09934 -1;22714 -1;27564 -1;27852 -1;29774 -1;32172 -1;32387 -1;33351 -1;33615 -1;23706 -1;32739 -1;33192 -1;37157 -1;38468 -1;38572 -1;39220 -1;39389 -1;31380 -1;38801 -1;39128 -1;40932 -1;40973 -1;41038 -1;41217 -1;41308 -1;33549 -1;39301 -1;40385 -1;41528 -1;41578 -1;41627 -1;41711 -1;41816 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09934 B11904.82;22714 B11904.143;27564 B11904.91;27852 B11904.119;29774 B11904.92;32172 B11904.133;32387 B11904.93;33351 B11904.120;33615 B11904.94;23706 B11904.140;32739 B11904.95;33192 B11904.121;37157 B11904.96;38468 B11904.134;38572 B11904.97;39220 B11904.122;39389 B11904.98;31380 B11904.144;38801 B11904.107;39128 B11904.127;40932 B11904.108;40973 B11904.137;41038 B11904.109;41217 B11904.128;41308 B11904.110;33549 B11904.142;39301 B11904.111;40385 B11904.129;41528 B11904.112;41578 B11904.138;41627 B11904.113;41711 B11904.130;41816 B11904.114"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09932 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-4704141) 67108864, degreeTerms% "09932 1;09933 -1;26014 -1;27666 -1;32238 -1;32445 -1;29088 -1;29841 -1;33406 -1;33706 -1;28678 -1;34978 -1;38520 -1;38638 -1;37281 -1;37417 -1;39471 -1;39653 -1;31380 -1;38801 -1;39128 -1;40932 -1;40973 -1;41038 -1;41217 -1;41308 -1;33549 -1;39301 -1;40385 -1;41528 -1;41578 -1;41627 -1;41711 -1;41816 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09933 B11904.82;26014 B11904.145;27666 B11904.99;32238 B11904.123;32445 B11904.100;29088 B11904.135;29841 B11904.152;33406 B11904.124;33706 B11904.102;28678 B11904.141;34978 B11904.103;38520 B11904.125;38638 B11904.104;37281 B11904.136;37417 B11904.146;39471 B11904.126;39653 B11904.106;31380 B11904.144;38801 B11904.107;39128 B11904.127;40932 B11904.108;40973 B11904.137;41038 B11904.109;41217 B11904.128;41308 B11904.110;33549 B11904.142;39301 B11904.111;40385 B11904.129;41528 B11904.112;41578 B11904.138;41627 B11904.113;41711 B11904.130;41816 B11904.114"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09939 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-912335) 16777216, degreeTerms% "09939 1;09945 -1;18321 -1;20256 -1;20299 -1;21210 -1;24957 -1;28745 -1;28816 -1;31566 -1;27560 -1;29772 -1;32385 -1;33614 -1;32748 -1;37159 -1;38573 -1;39390 -1;27667 -1;32446 -1;29842 -1;33707 -1;34981 -1;38639 -1;37418 -1;39654 -1;38798 -1;40931 -1;41039 -1;41309 -1;39311 -1;41529 -1;41628 -1;41817 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09945 B11904.82;18321 B11904.83;20256 B11904.84;20299 B11904.85;21210 B11904.86;24957 B11904.87;28745 B11904.88;28816 B11904.89;31566 B11904.90;27560 B11904.91;29772 B11904.92;32385 B11904.93;33614 B11904.94;32748 B11904.95;37159 B11904.96;38573 B11904.97;39390 B11904.98;27667 B11904.99;32446 B11904.100;29842 B11904.101;33707 B11904.102;34981 B11904.103;38639 B11904.104;37418 B11904.146;39654 B11904.106;38798 B11904.107;40931 B11904.108;41039 B11904.109;41309 B11904.110;39311 B11904.111;41529 B11904.112;41628 B11904.113;41817 B11904.114"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09939 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-4858641) 67108864, degreeTerms% "09939 1;09944 -1;19091 -1;20256 -1;21121 -1;21210 -1;27752 -1;28745 -1;31435 -1;31566 -1;27848 -1;29772 -1;33350 -1;33614 -1;33201 -1;37159 -1;39221 -1;39390 -1;32239 -1;32446 -1;33407 -1;33707 -1;38521 -1;38639 -1;39472 -1;39654 -1;39125 -1;40931 -1;41218 -1;41309 -1;40392 -1;41529 -1;41712 -1;41817 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09944 B11904.82;19091 B11904.115;20256 B11904.84;21121 B11904.116;21210 B11904.86;27752 B11904.117;28745 B11904.88;31435 B11904.118;31566 B11904.90;27848 B11904.119;29772 B11904.92;33350 B11904.120;33614 B11904.94;33201 B11904.121;37159 B11904.96;39221 B11904.122;39390 B11904.98;32239 B11904.123;32446 B11904.100;33407 B11904.124;33707 B11904.102;38521 B11904.125;38639 B11904.104;39472 B11904.126;39654 B11904.106;39125 B11904.127;40931 B11904.108;41218 B11904.128;41309 B11904.110;40392 B11904.129;41529 B11904.112;41712 B11904.130;41817 B11904.114"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09939 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2899069) 67108864, degreeTerms% "09939 1;09943 -1;19519 -1;20299 -1;21121 -1;21210 -1;28342 -1;28816 -1;31435 -1;31566 -1;32170 -1;32385 -1;33350 -1;33614 -1;38469 -1;38573 -1;39221 -1;39390 -1;29105 -1;29842 -1;33407 -1;33707 -1;37283 -1;37418 -1;39472 -1;39654 -1;40974 -1;41039 -1;41218 -1;41309 -1;41579 -1;41628 -1;41712 -1;41817 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09943 B11904.82;19519 B11904.131;20299 B11904.85;21121 B11904.116;21210 B11904.86;28342 B11904.132;28816 B11904.89;31435 B11904.118;31566 B11904.90;32170 B11904.133;32385 B11904.93;33350 B11904.120;33614 B11904.94;38469 B11904.134;38573 B11904.97;39221 B11904.122;39390 B11904.98;29105 B11904.135;29842 B11904.101;33407 B11904.124;33707 B11904.102;37283 B11904.136;37418 B11904.146;39472 B11904.126;39654 B11904.106;40974 B11904.137;41039 B11904.109;41218 B11904.128;41309 B11904.110;41579 B11904.138;41628 B11904.113;41712 B11904.130;41817 B11904.114"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09939 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-43057) 33554432, degreeTerms% "09939 1;09942 -1;22257 -1;24957 -1;27752 -1;28745 -1;28342 -1;28816 -1;31435 -1;31566 -1;23713 -1;32748 -1;33201 -1;37159 -1;38469 -1;38573 -1;39221 -1;39390 -1;28704 -1;34981 -1;38521 -1;38639 -1;37283 -1;37418 -1;39472 -1;39654 -1;33558 -1;39311 -1;40392 -1;41529 -1;41579 -1;41628 -1;41712 -1;41817 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09942 B11904.82;22257 B11904.139;24957 B11904.87;27752 B11904.117;28745 B11904.88;28342 B11904.132;28816 B11904.89;31435 B11904.118;31566 B11904.90;23713 B11904.140;32748 B11904.95;33201 B11904.121;37159 B11904.96;38469 B11904.134;38573 B11904.97;39221 B11904.122;39390 B11904.98;28704 B11904.141;34981 B11904.103;38521 B11904.125;38639 B11904.104;37283 B11904.136;37418 B11904.146;39472 B11904.126;39654 B11904.106;33558 B11904.142;39311 B11904.111;40392 B11904.129;41529 B11904.112;41579 B11904.138;41628 B11904.113;41712 B11904.130;41817 B11904.114"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09939 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-73749) 2097152, degreeTerms% "09939 1;09941 -1;22710 -1;27560 -1;27848 -1;29772 -1;32170 -1;32385 -1;33350 -1;33614 -1;23713 -1;32748 -1;33201 -1;37159 -1;38469 -1;38573 -1;39221 -1;39390 -1;31377 -1;38798 -1;39125 -1;40931 -1;40974 -1;41039 -1;41218 -1;41309 -1;33558 -1;39311 -1;40392 -1;41529 -1;41579 -1;41628 -1;41712 -1;41817 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09941 B11904.82;22710 B11904.143;27560 B11904.91;27848 B11904.119;29772 B11904.92;32170 B11904.133;32385 B11904.93;33350 B11904.120;33614 B11904.94;23713 B11904.140;32748 B11904.95;33201 B11904.121;37159 B11904.96;38469 B11904.134;38573 B11904.97;39221 B11904.122;39390 B11904.98;31377 B11904.149;38798 B11904.107;39125 B11904.127;40931 B11904.108;40974 B11904.137;41039 B11904.109;41218 B11904.128;41309 B11904.110;33558 B11904.142;39311 B11904.111;40392 B11904.129;41529 B11904.112;41579 B11904.138;41628 B11904.113;41712 B11904.130;41817 B11904.114"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12048
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12064

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09939 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-51273) 2097152, degreeTerms% "09939 1;09940 -1;26016 -1;27667 -1;32239 -1;32446 -1;29105 -1;29842 -1;33407 -1;33707 -1;28704 -1;34981 -1;38521 -1;38639 -1;37283 -1;37418 -1;39472 -1;39654 -1;31377 -1;38798 -1;39125 -1;40931 -1;40974 -1;41039 -1;41218 -1;41309 -1;33558 -1;39311 -1;40392 -1;41529 -1;41579 -1;41628 -1;41712 -1;41817 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09940 B11904.82;26016 B11904.145;27667 B11904.99;32239 B11904.123;32446 B11904.100;29105 B11904.135;29842 B11904.101;33407 B11904.124;33707 B11904.102;28704 B11904.141;34981 B11904.103;38521 B11904.125;38639 B11904.104;37283 B11904.136;37418 B11904.146;39472 B11904.126;39654 B11904.106;31377 B11904.149;38798 B11904.107;39125 B11904.127;40931 B11904.108;40974 B11904.137;41039 B11904.109;41218 B11904.128;41309 B11904.110;33558 B11904.142;39311 B11904.111;40392 B11904.129;41529 B11904.112;41579 B11904.138;41628 B11904.113;41712 B11904.130;41817 B11904.114"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09946 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1043351) 33554432, degreeTerms% "09946 1;09952 -1;18322 -1;20257 -1;20290 -1;21211 -1;24958 -1;28747 -1;28805 -1;31568 -1;27582 -1;29792 -1;32396 -1;33626 -1;32768 -1;37169 -1;38574 -1;39391 -1;27635 -1;32427 -1;29820 -1;33685 -1;34969 -1;38630 -1;37406 -1;39641 -1;38823 -1;40933 -1;41025 -1;41310 -1;39330 -1;41530 -1;41617 -1;41818 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09952 B11904.82;18322 B11904.83;20257 B11904.84;20290 B11904.85;21211 B11904.86;24958 B11904.87;28747 B11904.88;28805 B11904.89;31568 B11904.90;27582 B11904.91;29792 B11904.92;32396 B11904.93;33626 B11904.94;32768 B11904.95;37169 B11904.96;38574 B11904.97;39391 B11904.98;27635 B11904.99;32427 B11904.100;29820 B11904.152;33685 B11904.102;34969 B11904.103;38630 B11904.104;37406 B11904.146;39641 B11904.106;38823 B11904.147;40933 B11904.108;41025 B11904.109;41310 B11904.110;39330 B11904.111;41530 B11904.112;41617 B11904.113;41818 B11904.114"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09946 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1274619) 67108864, degreeTerms% "09946 1;09951 -1;19092 -1;20257 -1;21122 -1;21211 -1;27753 -1;28747 -1;31437 -1;31568 -1;27865 -1;29792 -1;33361 -1;33626 -1;33226 -1;37169 -1;39222 -1;39391 -1;32220 -1;32427 -1;33385 -1;33685 -1;38511 -1;38630 -1;39459 -1;39641 -1;39186 -1;40933 -1;41219 -1;41310 -1;40409 -1;41530 -1;41713 -1;41818 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09951 B11904.82;19092 B11904.115;20257 B11904.84;21122 B11904.116;21211 B11904.86;27753 B11904.117;28747 B11904.88;31437 B11904.118;31568 B11904.90;27865 B11904.119;29792 B11904.92;33361 B11904.120;33626 B11904.94;33226 B11904.121;37169 B11904.96;39222 B11904.122;39391 B11904.98;32220 B11904.123;32427 B11904.100;33385 B11904.124;33685 B11904.102;38511 B11904.125;38630 B11904.104;39459 B11904.126;39641 B11904.106;39186 B11904.127;40933 B11904.108;41219 B11904.128;41310 B11904.110;40409 B11904.129;41530 B11904.112;41713 B11904.130;41818 B11904.114"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09946 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-393019) 16777216, degreeTerms% "09946 1;09950 -1;19540 -1;20290 -1;21122 -1;21211 -1;28331 -1;28805 -1;31437 -1;31568 -1;32182 -1;32396 -1;33361 -1;33626 -1;38470 -1;38574 -1;39222 -1;39391 -1;29109 -1;29820 -1;33385 -1;33685 -1;37261 -1;37406 -1;39459 -1;39641 -1;40961 -1;41025 -1;41219 -1;41310 -1;41568 -1;41617 -1;41713 -1;41818 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09950 B11904.82;19540 B11904.131;20290 B11904.85;21122 B11904.116;21211 B11904.86;28331 B11904.132;28805 B11904.89;31437 B11904.118;31568 B11904.90;32182 B11904.133;32396 B11904.93;33361 B11904.120;33626 B11904.94;38470 B11904.134;38574 B11904.97;39222 B11904.122;39391 B11904.98;29109 B11904.135;29820 B11904.152;33385 B11904.124;33685 B11904.102;37261 B11904.136;37406 B11904.146;39459 B11904.126;39641 B11904.106;40961 B11904.137;41025 B11904.109;41219 B11904.128;41310 B11904.110;41568 B11904.138;41617 B11904.113;41713 B11904.130;41818 B11904.114"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09946 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2690147) 67108864, degreeTerms% "09946 1;09949 -1;22268 -1;24958 -1;27753 -1;28747 -1;28331 -1;28805 -1;31437 -1;31568 -1;23725 -1;32768 -1;33226 -1;37169 -1;38470 -1;38574 -1;39222 -1;39391 -1;28688 -1;34969 -1;38511 -1;38630 -1;37261 -1;37406 -1;39459 -1;39641 -1;33574 -1;39330 -1;40409 -1;41530 -1;41568 -1;41617 -1;41713 -1;41818 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09949 B11904.82;22268 B11904.139;24958 B11904.87;27753 B11904.117;28747 B11904.88;28331 B11904.132;28805 B11904.89;31437 B11904.118;31568 B11904.90;23725 B11904.140;32768 B11904.95;33226 B11904.121;37169 B11904.96;38470 B11904.134;38574 B11904.97;39222 B11904.122;39391 B11904.98;28688 B11904.141;34969 B11904.103;38511 B11904.125;38630 B11904.104;37261 B11904.136;37406 B11904.146;39459 B11904.126;39641 B11904.106;33574 B11904.142;39330 B11904.111;40409 B11904.129;41530 B11904.112;41568 B11904.138;41617 B11904.113;41713 B11904.130;41818 B11904.114"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09946 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2720955) 67108864, degreeTerms% "09946 1;09948 -1;22751 -1;27582 -1;27865 -1;29792 -1;32182 -1;32396 -1;33361 -1;33626 -1;23725 -1;32768 -1;33226 -1;37169 -1;38470 -1;38574 -1;39222 -1;39391 -1;31391 -1;38823 -1;39186 -1;40933 -1;40961 -1;41025 -1;41219 -1;41310 -1;33574 -1;39330 -1;40409 -1;41530 -1;41568 -1;41617 -1;41713 -1;41818 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09948 B11904.82;22751 B11904.143;27582 B11904.91;27865 B11904.119;29792 B11904.92;32182 B11904.133;32396 B11904.93;33361 B11904.120;33626 B11904.94;23725 B11904.140;32768 B11904.95;33226 B11904.121;37169 B11904.96;38470 B11904.134;38574 B11904.97;39222 B11904.122;39391 B11904.98;31391 B11904.149;38823 B11904.147;39186 B11904.127;40933 B11904.108;40961 B11904.137;41025 B11904.109;41219 B11904.128;41310 B11904.110;33574 B11904.142;39330 B11904.111;40409 B11904.129;41530 B11904.112;41568 B11904.138;41617 B11904.113;41713 B11904.130;41818 B11904.114"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09946 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1519873) 67108864, degreeTerms% "09946 1;09947 -1;25982 -1;27635 -1;32220 -1;32427 -1;29109 -1;29820 -1;33385 -1;33685 -1;28688 -1;34969 -1;38511 -1;38630 -1;37261 -1;37406 -1;39459 -1;39641 -1;31391 -1;38823 -1;39186 -1;40933 -1;40961 -1;41025 -1;41219 -1;41310 -1;33574 -1;39330 -1;40409 -1;41530 -1;41568 -1;41617 -1;41713 -1;41818 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09947 B11904.82;25982 B11904.145;27635 B11904.99;32220 B11904.123;32427 B11904.100;29109 B11904.135;29820 B11904.152;33385 B11904.124;33685 B11904.102;28688 B11904.141;34969 B11904.103;38511 B11904.125;38630 B11904.104;37261 B11904.136;37406 B11904.146;39459 B11904.126;39641 B11904.106;31391 B11904.149;38823 B11904.147;39186 B11904.127;40933 B11904.108;40961 B11904.137;41025 B11904.109;41219 B11904.128;41310 B11904.110;33574 B11904.142;39330 B11904.111;40409 B11904.129;41530 B11904.112;41568 B11904.138;41617 B11904.113;41713 B11904.130;41818 B11904.114"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09953 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-526529) 8388608, degreeTerms% "09953 1;09959 -1;18324 -1;20259 -1;20294 -1;21212 -1;24960 -1;28748 -1;28810 -1;31569 -1;27586 -1;29793 -1;32397 -1;33628 -1;32726 -1;37170 -1;38575 -1;39393 -1;27644 -1;32435 -1;29830 -1;33693 -1;34973 -1;38635 -1;37413 -1;39649 -1;38811 -1;40935 -1;41032 -1;41315 -1;39295 -1;41532 -1;41623 -1;41819 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09959 B11904.82;18324 B11904.83;20259 B11904.84;20294 B11904.85;21212 B11904.86;24960 B11904.87;28748 B11904.88;28810 B11904.89;31569 B11904.90;27586 B11904.91;29793 B11904.92;32397 B11904.93;33628 B11904.94;32726 B11904.95;37170 B11904.96;38575 B11904.97;39393 B11904.98;27644 B11904.99;32435 B11904.100;29830 B11904.152;33693 B11904.102;34973 B11904.103;38635 B11904.104;37413 B11904.146;39649 B11904.106;38811 B11904.147;40935 B11904.108;41032 B11904.109;41315 B11904.110;39295 B11904.111;41532 B11904.112;41623 B11904.113;41819 B11904.114"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09953 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-4206751) 33554432, degreeTerms% "09953 1;09958 -1;19067 -1;20259 -1;21111 -1;21212 -1;27734 -1;28748 -1;31438 -1;31569 -1;27830 -1;29793 -1;33356 -1;33628 -1;33171 -1;37170 -1;39224 -1;39393 -1;32227 -1;32435 -1;33393 -1;33693 -1;38503 -1;38635 -1;39467 -1;39649 -1;39159 -1;40935 -1;41224 -1;41315 -1;40372 -1;41532 -1;41714 -1;41819 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09958 B11904.82;19067 B11904.115;20259 B11904.84;21111 B11904.150;21212 B11904.86;27734 B11904.154;28748 B11904.88;31438 B11904.118;31569 B11904.90;27830 B11904.119;29793 B11904.92;33356 B11904.151;33628 B11904.94;33171 B11904.121;37170 B11904.96;39224 B11904.122;39393 B11904.98;32227 B11904.123;32435 B11904.100;33393 B11904.124;33693 B11904.102;38503 B11904.155;38635 B11904.104;39467 B11904.126;39649 B11904.106;39159 B11904.127;40935 B11904.108;41224 B11904.128;41315 B11904.110;40372 B11904.129;41532 B11904.112;41714 B11904.130;41819 B11904.114"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09953 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1331765) 33554432, degreeTerms% "09953 1;09957 -1;19542 -1;20294 -1;21111 -1;21212 -1;28336 -1;28810 -1;31438 -1;31569 -1;32183 -1;32397 -1;33356 -1;33628 -1;38471 -1;38575 -1;39224 -1;39393 -1;29115 -1;29830 -1;33393 -1;33693 -1;37268 -1;37413 -1;39467 -1;39649 -1;40970 -1;41032 -1;41224 -1;41315 -1;41574 -1;41623 -1;41714 -1;41819 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09957 B11904.82;19542 B11904.131;20294 B11904.85;21111 B11904.150;21212 B11904.86;28336 B11904.132;28810 B11904.89;31438 B11904.118;31569 B11904.90;32183 B11904.133;32397 B11904.93;33356 B11904.151;33628 B11904.94;38471 B11904.134;38575 B11904.97;39224 B11904.122;39393 B11904.98;29115 B11904.135;29830 B11904.152;33393 B11904.124;33693 B11904.102;37268 B11904.136;37413 B11904.146;39467 B11904.126;39649 B11904.106;40970 B11904.137;41032 B11904.109;41224 B11904.128;41315 B11904.110;41574 B11904.138;41623 B11904.113;41714 B11904.130;41819 B11904.114"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09953 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2798725) 67108864, degreeTerms% "09953 1;09956 -1;22241 -1;24960 -1;27734 -1;28748 -1;28336 -1;28810 -1;31438 -1;31569 -1;23702 -1;32726 -1;33171 -1;37170 -1;38471 -1;38575 -1;39224 -1;39393 -1;28667 -1;34973 -1;38503 -1;38635 -1;37268 -1;37413 -1;39467 -1;39649 -1;33535 -1;39295 -1;40372 -1;41532 -1;41574 -1;41623 -1;41714 -1;41819 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09956 B11904.82;22241 B11904.139;24960 B11904.87;27734 B11904.154;28748 B11904.88;28336 B11904.132;28810 B11904.89;31438 B11904.118;31569 B11904.90;23702 B11904.140;32726 B11904.95;33171 B11904.121;37170 B11904.96;38471 B11904.134;38575 B11904.97;39224 B11904.122;39393 B11904.98;28667 B11904.141;34973 B11904.103;38503 B11904.155;38635 B11904.104;37268 B11904.136;37413 B11904.146;39467 B11904.126;39649 B11904.106;33535 B11904.142;39295 B11904.111;40372 B11904.129;41532 B11904.112;41574 B11904.138;41623 B11904.113;41714 B11904.130;41819 B11904.114"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09953 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2190021) 16777216, degreeTerms% "09953 1;09955 -1;22742 -1;27586 -1;27830 -1;29793 -1;32183 -1;32397 -1;33356 -1;33628 -1;23702 -1;32726 -1;33171 -1;37170 -1;38471 -1;38575 -1;39224 -1;39393 -1;31395 -1;38811 -1;39159 -1;40935 -1;40970 -1;41032 -1;41224 -1;41315 -1;33535 -1;39295 -1;40372 -1;41532 -1;41574 -1;41623 -1;41714 -1;41819 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09955 B11904.82;22742 B11904.143;27586 B11904.91;27830 B11904.119;29793 B11904.92;32183 B11904.133;32397 B11904.93;33356 B11904.151;33628 B11904.94;23702 B11904.140;32726 B11904.95;33171 B11904.121;37170 B11904.96;38471 B11904.134;38575 B11904.97;39224 B11904.122;39393 B11904.98;31395 B11904.149;38811 B11904.147;39159 B11904.127;40935 B11904.108;40970 B11904.137;41032 B11904.109;41224 B11904.128;41315 B11904.110;33535 B11904.142;39295 B11904.111;40372 B11904.129;41532 B11904.112;41574 B11904.138;41623 B11904.113;41714 B11904.130;41819 B11904.114"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09953 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-399419) 4194304, degreeTerms% "09953 1;09954 -1;25989 -1;27644 -1;32227 -1;32435 -1;29115 -1;29830 -1;33393 -1;33693 -1;28667 -1;34973 -1;38503 -1;38635 -1;37268 -1;37413 -1;39467 -1;39649 -1;31395 -1;38811 -1;39159 -1;40935 -1;40970 -1;41032 -1;41224 -1;41315 -1;33535 -1;39295 -1;40372 -1;41532 -1;41574 -1;41623 -1;41714 -1;41819 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09954 B11904.82;25989 B11904.145;27644 B11904.99;32227 B11904.123;32435 B11904.100;29115 B11904.135;29830 B11904.152;33393 B11904.124;33693 B11904.102;28667 B11904.141;34973 B11904.103;38503 B11904.155;38635 B11904.104;37268 B11904.136;37413 B11904.146;39467 B11904.126;39649 B11904.106;31395 B11904.149;38811 B11904.147;39159 B11904.127;40935 B11904.108;40970 B11904.137;41032 B11904.109;41224 B11904.128;41315 B11904.110;33535 B11904.142;39295 B11904.111;40372 B11904.129;41532 B11904.112;41574 B11904.138;41623 B11904.113;41714 B11904.130;41819 B11904.114"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09960 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-4211917) 67108864, degreeTerms% "09960 1;09966 -1;18325 -1;20260 -1;20295 -1;21213 -1;24963 -1;28750 -1;28811 -1;31570 -1;27587 -1;29795 -1;32398 -1;33629 -1;32770 -1;37172 -1;38576 -1;39394 -1;27640 -1;32433 -1;29828 -1;33692 -1;34974 -1;38636 -1;37415 -1;39650 -1;38825 -1;40936 -1;41033 -1;41316 -1;39334 -1;41533 -1;41624 -1;41820 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09966 B11904.82;18325 B11904.83;20260 B11904.84;20295 B11904.85;21213 B11904.86;24963 B11904.87;28750 B11904.88;28811 B11904.89;31570 B11904.90;27587 B11904.91;29795 B11904.92;32398 B11904.93;33629 B11904.94;32770 B11904.95;37172 B11904.96;38576 B11904.97;39394 B11904.98;27640 B11904.99;32433 B11904.100;29828 B11904.152;33692 B11904.102;34974 B11904.103;38636 B11904.104;37415 B11904.146;39650 B11904.106;38825 B11904.107;40936 B11904.108;41033 B11904.109;41316 B11904.110;39334 B11904.111;41533 B11904.112;41624 B11904.113;41820 B11904.114"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09960 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-195323) 4194304, degreeTerms% "09960 1;09965 -1;19074 -1;20260 -1;21123 -1;21213 -1;27742 -1;28750 -1;31440 -1;31570 -1;27838 -1;29795 -1;33362 -1;33629 -1;33223 -1;37172 -1;39225 -1;39394 -1;32225 -1;32433 -1;33392 -1;33692 -1;38516 -1;38636 -1;39468 -1;39650 -1;39177 -1;40936 -1;41225 -1;41316 -1;40404 -1;41533 -1;41715 -1;41820 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09965 B11904.82;19074 B11904.115;20260 B11904.84;21123 B11904.116;21213 B11904.86;27742 B11904.154;28750 B11904.88;31440 B11904.118;31570 B11904.90;27838 B11904.119;29795 B11904.92;33362 B11904.120;33629 B11904.94;33223 B11904.121;37172 B11904.96;39225 B11904.122;39394 B11904.98;32225 B11904.123;32433 B11904.100;33392 B11904.124;33692 B11904.102;38516 B11904.125;38636 B11904.104;39468 B11904.126;39650 B11904.106;39177 B11904.127;40936 B11904.108;41225 B11904.128;41316 B11904.110;40404 B11904.129;41533 B11904.112;41715 B11904.130;41820 B11904.114"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09960 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-6603835) 67108864, degreeTerms% "09960 1;09964 -1;19543 -1;20295 -1;21123 -1;21213 -1;28337 -1;28811 -1;31440 -1;31570 -1;32184 -1;32398 -1;33362 -1;33629 -1;38472 -1;38576 -1;39225 -1;39394 -1;29113 -1;29828 -1;33392 -1;33692 -1;37270 -1;37415 -1;39468 -1;39650 -1;40969 -1;41033 -1;41225 -1;41316 -1;41575 -1;41624 -1;41715 -1;41820 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09964 B11904.82;19543 B11904.131;20295 B11904.85;21123 B11904.116;21213 B11904.86;28337 B11904.132;28811 B11904.89;31440 B11904.118;31570 B11904.90;32184 B11904.133;32398 B11904.93;33362 B11904.120;33629 B11904.94;38472 B11904.134;38576 B11904.97;39225 B11904.122;39394 B11904.98;29113 B11904.135;29828 B11904.152;33392 B11904.124;33692 B11904.102;37270 B11904.136;37415 B11904.146;39468 B11904.126;39650 B11904.106;40969 B11904.137;41033 B11904.109;41225 B11904.128;41316 B11904.110;41575 B11904.138;41624 B11904.113;41715 B11904.130;41820 B11904.114"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12064
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12080

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09960 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-5119773) 67108864, degreeTerms% "09960 1;09963 -1;22269 -1;24963 -1;27742 -1;28750 -1;28337 -1;28811 -1;31440 -1;31570 -1;23726 -1;32770 -1;33223 -1;37172 -1;38472 -1;38576 -1;39225 -1;39394 -1;28689 -1;34974 -1;38516 -1;38636 -1;37270 -1;37415 -1;39468 -1;39650 -1;33575 -1;39334 -1;40404 -1;41533 -1;41575 -1;41624 -1;41715 -1;41820 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09963 B11904.82;22269 B11904.139;24963 B11904.87;27742 B11904.154;28750 B11904.88;28337 B11904.132;28811 B11904.89;31440 B11904.118;31570 B11904.90;23726 B11904.140;32770 B11904.95;33223 B11904.121;37172 B11904.96;38472 B11904.134;38576 B11904.97;39225 B11904.122;39394 B11904.98;28689 B11904.141;34974 B11904.103;38516 B11904.125;38636 B11904.104;37270 B11904.136;37415 B11904.146;39468 B11904.126;39650 B11904.106;33575 B11904.142;39334 B11904.111;40404 B11904.129;41533 B11904.112;41575 B11904.138;41624 B11904.113;41715 B11904.130;41820 B11904.114"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09960 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3772461) 67108864, degreeTerms% "09960 1;09962 -1;22752 -1;27587 -1;27838 -1;29795 -1;32184 -1;32398 -1;33362 -1;33629 -1;23726 -1;32770 -1;33223 -1;37172 -1;38472 -1;38576 -1;39225 -1;39394 -1;31392 -1;38825 -1;39177 -1;40936 -1;40969 -1;41033 -1;41225 -1;41316 -1;33575 -1;39334 -1;40404 -1;41533 -1;41575 -1;41624 -1;41715 -1;41820 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09962 B11904.82;22752 B11904.143;27587 B11904.91;27838 B11904.119;29795 B11904.92;32184 B11904.133;32398 B11904.93;33362 B11904.120;33629 B11904.94;23726 B11904.140;32770 B11904.95;33223 B11904.121;37172 B11904.96;38472 B11904.134;38576 B11904.97;39225 B11904.122;39394 B11904.98;31392 B11904.149;38825 B11904.107;39177 B11904.127;40936 B11904.108;40969 B11904.137;41033 B11904.109;41225 B11904.128;41316 B11904.110;33575 B11904.142;39334 B11904.111;40404 B11904.129;41533 B11904.112;41575 B11904.138;41624 B11904.113;41715 B11904.130;41820 B11904.114"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09960 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-3468219) 67108864, degreeTerms% "09960 1;09961 -1;25983 -1;27640 -1;32225 -1;32433 -1;29113 -1;29828 -1;33392 -1;33692 -1;28689 -1;34974 -1;38516 -1;38636 -1;37270 -1;37415 -1;39468 -1;39650 -1;31392 -1;38825 -1;39177 -1;40936 -1;40969 -1;41033 -1;41225 -1;41316 -1;33575 -1;39334 -1;40404 -1;41533 -1;41575 -1;41624 -1;41715 -1;41820 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09961 B11904.82;25983 B11904.145;27640 B11904.99;32225 B11904.123;32433 B11904.100;29113 B11904.135;29828 B11904.152;33392 B11904.124;33692 B11904.102;28689 B11904.141;34974 B11904.103;38516 B11904.125;38636 B11904.104;37270 B11904.136;37415 B11904.146;39468 B11904.126;39650 B11904.106;31392 B11904.149;38825 B11904.107;39177 B11904.127;40936 B11904.108;40969 B11904.137;41033 B11904.109;41225 B11904.128;41316 B11904.110;33575 B11904.142;39334 B11904.111;40404 B11904.129;41533 B11904.112;41575 B11904.138;41624 B11904.113;41715 B11904.130;41820 B11904.114"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09967 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-5290079) 67108864, degreeTerms% "09967 1;09973 -1;18326 -1;20262 -1;20292 -1;21214 -1;24961 -1;28751 -1;28807 -1;31571 -1;27588 -1;29798 -1;32400 -1;33632 -1;32743 -1;37174 -1;38580 -1;39398 -1;27642 -1;32431 -1;29825 -1;33689 -1;34972 -1;38632 -1;37409 -1;39644 -1;38818 -1;40937 -1;41030 -1;41317 -1;39304 -1;41534 -1;41621 -1;41821 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09973 B11904.82;18326 B11904.83;20262 B11904.84;20292 B11904.85;21214 B11904.86;24961 B11904.87;28751 B11904.88;28807 B11904.89;31571 B11904.90;27588 B11904.91;29798 B11904.92;32400 B11904.93;33632 B11904.94;32743 B11904.95;37174 B11904.96;38580 B11904.97;39398 B11904.98;27642 B11904.99;32431 B11904.100;29825 B11904.152;33689 B11904.102;34972 B11904.103;38632 B11904.104;37409 B11904.146;39644 B11904.106;38818 B11904.147;40937 B11904.153;41030 B11904.109;41317 B11904.110;39304 B11904.111;41534 B11904.112;41621 B11904.113;41821 B11904.114"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09967 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-7234719) 67108864, degreeTerms% "09967 1;09972 -1;19093 -1;20262 -1;21124 -1;21214 -1;27751 -1;28751 -1;31441 -1;31571 -1;27866 -1;29798 -1;33365 -1;33632 -1;33198 -1;37174 -1;39229 -1;39398 -1;32223 -1;32431 -1;33389 -1;33689 -1;38513 -1;38632 -1;39462 -1;39644 -1;39172 -1;40937 -1;41226 -1;41317 -1;40389 -1;41534 -1;41716 -1;41821 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09972 B11904.82;19093 B11904.115;20262 B11904.84;21124 B11904.116;21214 B11904.86;27751 B11904.154;28751 B11904.88;31441 B11904.118;31571 B11904.90;27866 B11904.119;29798 B11904.92;33365 B11904.120;33632 B11904.94;33198 B11904.121;37174 B11904.96;39229 B11904.122;39398 B11904.98;32223 B11904.123;32431 B11904.100;33389 B11904.124;33689 B11904.102;38513 B11904.125;38632 B11904.104;39462 B11904.126;39644 B11904.106;39172 B11904.127;40937 B11904.153;41226 B11904.128;41317 B11904.110;40389 B11904.129;41534 B11904.112;41716 B11904.130;41821 B11904.114"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09967 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-5031759) 67108864, degreeTerms% "09967 1;09971 -1;19510 -1;20292 -1;21124 -1;21214 -1;28333 -1;28807 -1;31441 -1;31571 -1;32187 -1;32400 -1;33365 -1;33632 -1;38474 -1;38580 -1;39229 -1;39398 -1;29085 -1;29825 -1;33389 -1;33689 -1;37264 -1;37409 -1;39462 -1;39644 -1;40965 -1;41030 -1;41226 -1;41317 -1;41572 -1;41621 -1;41716 -1;41821 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09971 B11904.82;19510 B11904.131;20292 B11904.85;21124 B11904.116;21214 B11904.86;28333 B11904.132;28807 B11904.89;31441 B11904.118;31571 B11904.90;32187 B11904.133;32400 B11904.93;33365 B11904.120;33632 B11904.94;38474 B11904.134;38580 B11904.97;39229 B11904.122;39398 B11904.98;29085 B11904.135;29825 B11904.152;33389 B11904.124;33689 B11904.102;37264 B11904.136;37409 B11904.146;39462 B11904.126;39644 B11904.106;40965 B11904.137;41030 B11904.109;41226 B11904.128;41317 B11904.110;41572 B11904.138;41621 B11904.113;41716 B11904.130;41821 B11904.114"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09967 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3796223) 67108864, degreeTerms% "09967 1;09970 -1;22248 -1;24961 -1;27751 -1;28751 -1;28333 -1;28807 -1;31441 -1;31571 -1;23710 -1;32743 -1;33198 -1;37174 -1;38474 -1;38580 -1;39229 -1;39398 -1;28675 -1;34972 -1;38513 -1;38632 -1;37264 -1;37409 -1;39462 -1;39644 -1;33552 -1;39304 -1;40389 -1;41534 -1;41572 -1;41621 -1;41716 -1;41821 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09970 B11904.82;22248 B11904.139;24961 B11904.87;27751 B11904.154;28751 B11904.88;28333 B11904.132;28807 B11904.89;31441 B11904.118;31571 B11904.90;23710 B11904.140;32743 B11904.95;33198 B11904.121;37174 B11904.96;38474 B11904.134;38580 B11904.97;39229 B11904.122;39398 B11904.98;28675 B11904.141;34972 B11904.103;38513 B11904.125;38632 B11904.104;37264 B11904.136;37409 B11904.146;39462 B11904.126;39644 B11904.106;33552 B11904.142;39304 B11904.111;40389 B11904.129;41534 B11904.112;41572 B11904.138;41621 B11904.113;41716 B11904.130;41821 B11904.114"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09967 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-10863887) 67108864, degreeTerms% "09967 1;09969 -1;22746 -1;27588 -1;27866 -1;29798 -1;32187 -1;32400 -1;33365 -1;33632 -1;23710 -1;32743 -1;33198 -1;37174 -1;38474 -1;38580 -1;39229 -1;39398 -1;31396 -1;38818 -1;39172 -1;40937 -1;40965 -1;41030 -1;41226 -1;41317 -1;33552 -1;39304 -1;40389 -1;41534 -1;41572 -1;41621 -1;41716 -1;41821 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09969 B11904.82;22746 B11904.143;27588 B11904.91;27866 B11904.119;29798 B11904.92;32187 B11904.133;32400 B11904.93;33365 B11904.120;33632 B11904.94;23710 B11904.140;32743 B11904.95;33198 B11904.121;37174 B11904.96;38474 B11904.134;38580 B11904.97;39229 B11904.122;39398 B11904.98;31396 B11904.149;38818 B11904.147;39172 B11904.127;40937 B11904.153;40965 B11904.137;41030 B11904.109;41226 B11904.128;41317 B11904.110;33552 B11904.142;39304 B11904.111;40389 B11904.129;41534 B11904.112;41572 B11904.138;41621 B11904.113;41716 B11904.130;41821 B11904.114"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09967 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-10234937) 67108864, degreeTerms% "09967 1;09968 -1;25988 -1;27642 -1;32223 -1;32431 -1;29085 -1;29825 -1;33389 -1;33689 -1;28675 -1;34972 -1;38513 -1;38632 -1;37264 -1;37409 -1;39462 -1;39644 -1;31396 -1;38818 -1;39172 -1;40937 -1;40965 -1;41030 -1;41226 -1;41317 -1;33552 -1;39304 -1;40389 -1;41534 -1;41572 -1;41621 -1;41716 -1;41821 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09968 B11904.82;25988 B11904.145;27642 B11904.99;32223 B11904.123;32431 B11904.100;29085 B11904.135;29825 B11904.152;33389 B11904.124;33689 B11904.102;28675 B11904.141;34972 B11904.103;38513 B11904.125;38632 B11904.104;37264 B11904.136;37409 B11904.146;39462 B11904.126;39644 B11904.106;31396 B11904.149;38818 B11904.147;39172 B11904.127;40937 B11904.153;40965 B11904.137;41030 B11904.109;41226 B11904.128;41317 B11904.110;33552 B11904.142;39304 B11904.111;40389 B11904.129;41534 B11904.112;41572 B11904.138;41621 B11904.113;41716 B11904.130;41821 B11904.114"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09974 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-6335829) 67108864, degreeTerms% "09974 1;09980 -1;18327 -1;20263 -1;20293 -1;21215 -1;24964 -1;28752 -1;28809 -1;31572 -1;27584 -1;29796 -1;32399 -1;33631 -1;32761 -1;37176 -1;38581 -1;39399 -1;27643 -1;32432 -1;29827 -1;33690 -1;34975 -1;38633 -1;37411 -1;39645 -1;38818 -1;40937 -1;41031 -1;41318 -1;39325 -1;41535 -1;41622 -1;41822 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09980 B11904.82;18327 B11904.83;20263 B11904.84;20293 B11904.85;21215 B11904.86;24964 B11904.87;28752 B11904.88;28809 B11904.89;31572 B11904.90;27584 B11904.91;29796 B11904.92;32399 B11904.93;33631 B11904.94;32761 B11904.95;37176 B11904.96;38581 B11904.97;39399 B11904.98;27643 B11904.99;32432 B11904.100;29827 B11904.152;33690 B11904.102;34975 B11904.103;38633 B11904.104;37411 B11904.146;39645 B11904.106;38818 B11904.107;40937 B11904.108;41031 B11904.109;41318 B11904.110;39325 B11904.111;41535 B11904.112;41622 B11904.113;41822 B11904.114"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09974 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-5778899) 33554432, degreeTerms% "09974 1;09979 -1;19094 -1;20263 -1;21126 -1;21215 -1;27755 -1;28752 -1;31443 -1;31572 -1;27856 -1;29796 -1;33364 -1;33631 -1;33216 -1;37176 -1;39230 -1;39399 -1;32224 -1;32432 -1;33390 -1;33690 -1;38514 -1;38633 -1;39463 -1;39645 -1;39151 -1;40937 -1;41227 -1;41318 -1;40401 -1;41535 -1;41717 -1;41822 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09979 B11904.82;19094 B11904.115;20263 B11904.84;21126 B11904.116;21215 B11904.86;27755 B11904.117;28752 B11904.88;31443 B11904.118;31572 B11904.90;27856 B11904.119;29796 B11904.92;33364 B11904.120;33631 B11904.94;33216 B11904.121;37176 B11904.96;39230 B11904.122;39399 B11904.98;32224 B11904.123;32432 B11904.100;33390 B11904.124;33690 B11904.102;38514 B11904.125;38633 B11904.104;39463 B11904.126;39645 B11904.106;39151 B11904.127;40937 B11904.108;41227 B11904.128;41318 B11904.110;40401 B11904.129;41535 B11904.112;41717 B11904.130;41822 B11904.114"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09974 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-4077249) 67108864, degreeTerms% "09974 1;09978 -1;19518 -1;20293 -1;21126 -1;21215 -1;28335 -1;28809 -1;31443 -1;31572 -1;32185 -1;32399 -1;33364 -1;33631 -1;38475 -1;38581 -1;39230 -1;39399 -1;29102 -1;29827 -1;33390 -1;33690 -1;37266 -1;37411 -1;39463 -1;39645 -1;40966 -1;41031 -1;41227 -1;41318 -1;41573 -1;41622 -1;41717 -1;41822 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09978 B11904.82;19518 B11904.131;20293 B11904.85;21126 B11904.116;21215 B11904.86;28335 B11904.132;28809 B11904.89;31443 B11904.118;31572 B11904.90;32185 B11904.133;32399 B11904.93;33364 B11904.120;33631 B11904.94;38475 B11904.134;38581 B11904.97;39230 B11904.122;39399 B11904.98;29102 B11904.135;29827 B11904.152;33390 B11904.124;33690 B11904.102;37266 B11904.136;37411 B11904.146;39463 B11904.126;39645 B11904.106;40966 B11904.137;41031 B11904.109;41227 B11904.128;41318 B11904.110;41573 B11904.138;41622 B11904.113;41717 B11904.130;41822 B11904.114"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09974 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (954691) 67108864, degreeTerms% "09974 1;09977 -1;22263 -1;24964 -1;27755 -1;28752 -1;28335 -1;28809 -1;31443 -1;31572 -1;23720 -1;32761 -1;33216 -1;37176 -1;38475 -1;38581 -1;39230 -1;39399 -1;28692 -1;34975 -1;38514 -1;38633 -1;37266 -1;37411 -1;39463 -1;39645 -1;33570 -1;39325 -1;40401 -1;41535 -1;41573 -1;41622 -1;41717 -1;41822 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09977 B11904.82;22263 B11904.139;24964 B11904.87;27755 B11904.117;28752 B11904.88;28335 B11904.132;28809 B11904.89;31443 B11904.118;31572 B11904.90;23720 B11904.140;32761 B11904.95;33216 B11904.121;37176 B11904.96;38475 B11904.134;38581 B11904.97;39230 B11904.122;39399 B11904.98;28692 B11904.141;34975 B11904.103;38514 B11904.125;38633 B11904.104;37266 B11904.136;37411 B11904.146;39463 B11904.126;39645 B11904.106;33570 B11904.142;39325 B11904.111;40401 B11904.129;41535 B11904.112;41573 B11904.138;41622 B11904.113;41717 B11904.130;41822 B11904.114"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09974 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3667315) 33554432, degreeTerms% "09974 1;09976 -1;22724 -1;27584 -1;27856 -1;29796 -1;32185 -1;32399 -1;33364 -1;33631 -1;23720 -1;32761 -1;33216 -1;37176 -1;38475 -1;38581 -1;39230 -1;39399 -1;31384 -1;38818 -1;39151 -1;40937 -1;40966 -1;41031 -1;41227 -1;41318 -1;33570 -1;39325 -1;40401 -1;41535 -1;41573 -1;41622 -1;41717 -1;41822 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09976 B11904.82;22724 B11904.143;27584 B11904.91;27856 B11904.119;29796 B11904.92;32185 B11904.133;32399 B11904.93;33364 B11904.120;33631 B11904.94;23720 B11904.140;32761 B11904.95;33216 B11904.121;37176 B11904.96;38475 B11904.134;38581 B11904.97;39230 B11904.122;39399 B11904.98;31384 B11904.149;38818 B11904.107;39151 B11904.127;40937 B11904.108;40966 B11904.137;41031 B11904.109;41227 B11904.128;41318 B11904.110;33570 B11904.142;39325 B11904.111;40401 B11904.129;41535 B11904.112;41573 B11904.138;41622 B11904.113;41717 B11904.130;41822 B11904.114"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09974 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-327361) 8388608, degreeTerms% "09974 1;09975 -1;25990 -1;27643 -1;32224 -1;32432 -1;29102 -1;29827 -1;33390 -1;33690 -1;28692 -1;34975 -1;38514 -1;38633 -1;37266 -1;37411 -1;39463 -1;39645 -1;31384 -1;38818 -1;39151 -1;40937 -1;40966 -1;41031 -1;41227 -1;41318 -1;33570 -1;39325 -1;40401 -1;41535 -1;41573 -1;41622 -1;41717 -1;41822 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09975 B11904.82;25990 B11904.145;27643 B11904.99;32224 B11904.123;32432 B11904.100;29102 B11904.135;29827 B11904.152;33390 B11904.124;33690 B11904.102;28692 B11904.141;34975 B11904.103;38514 B11904.125;38633 B11904.104;37266 B11904.136;37411 B11904.146;39463 B11904.126;39645 B11904.106;31384 B11904.149;38818 B11904.107;39151 B11904.127;40937 B11904.108;40966 B11904.137;41031 B11904.109;41227 B11904.128;41318 B11904.110;33570 B11904.142;39325 B11904.111;40401 B11904.129;41535 B11904.112;41573 B11904.138;41622 B11904.113;41717 B11904.130;41822 B11904.114"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09981 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1314079) 67108864, degreeTerms% "09981 1;09987 -1;18333 -1;20264 -1;20311 -1;21216 -1;24971 -1;28754 -1;28835 -1;31574 -1;27604 -1;29799 -1;32402 -1;33641 -1;32719 -1;37177 -1;38582 -1;39408 -1;27689 -1;32463 -1;29856 -1;33737 -1;34994 -1;38655 -1;37436 -1;39693 -1;38807 -1;40942 -1;41067 -1;41345 -1;39290 -1;41536 -1;41631 -1;41823 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09987 B11904.82;18333 B11904.83;20264 B11904.84;20311 B11904.85;21216 B11904.86;24971 B11904.87;28754 B11904.88;28835 B11904.89;31574 B11904.90;27604 B11904.91;29799 B11904.92;32402 B11904.93;33641 B11904.94;32719 B11904.95;37177 B11904.96;38582 B11904.97;39408 B11904.98;27689 B11904.99;32463 B11904.100;29856 B11904.101;33737 B11904.102;34994 B11904.103;38655 B11904.104;37436 B11904.146;39693 B11904.106;38807 B11904.147;40942 B11904.108;41067 B11904.109;41345 B11904.110;39290 B11904.111;41536 B11904.112;41631 B11904.156;41823 B11904.114"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12080
end
