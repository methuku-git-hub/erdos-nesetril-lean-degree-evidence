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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows13056
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791
public import ENReplay.Keys.P021
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037
public import ENReplay.Keys.P044
public import ENReplay.Keys.P047
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import ENReplay.Keys.P069
public import ENReplay.Keys.P070

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows13184

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11170 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-481763) 33554432, degreeTerms% "11170 1;11172 -1;26146 -1;27995 -1;29259 -1;30109 -1;33191 -1;33704 -1;34089 -1;34490 -1;29936 -1;35735 -1;37563 -1;37724 -1;40384 -1;40484 -1;40645 -1;40724 -1;33556 -1;41166 -1;41576 -1;41683 -1;42107 -1;42243 -1;42487 -1;42610 -1;36409 -1;42374 -1;42931 -1;42984 -1;43082 -1;43114 -1;43180 -1;43256 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11172 B13056.128;26146 B13056.129;27995 B13056.76;29259 B13056.106;30109 B13056.77;33191 B13056.121;33704 B13056.78;34089 B13056.107;34490 B13056.79;29936 B13056.130;35735 B13056.84;37563 B13056.110;37724 B13056.85;40384 B13056.123;40484 B13056.86;40645 B13056.111;40724 B13056.87;33556 B13056.131;41166 B13056.92;41576 B13056.114;41683 B13056.93;42107 B13056.125;42243 B13056.94;42487 B13056.115;42610 B13056.95;36409 B13056.132;42374 B13056.100;42931 B13056.118;42984 B13056.101;43082 B13056.127;43114 B13056.102;43180 B13056.119;43256 B13056.103"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-481763) 33554432, degreeTerms% "11170 1;11172 -1;26146 -1;27995 -1;29259 -1;30109 -1;33191 -1;33704 -1;34089 -1;34490 -1;29936 -1;35735 -1;37563 -1;37724 -1;40384 -1;40484 -1;40645 -1;40724 -1;33556 -1;41166 -1;41576 -1;41683 -1;42107 -1;42243 -1;42487 -1;42610 -1;36409 -1;42374 -1;42931 -1;42984 -1;43082 -1;43114 -1;43180 -1;43256 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11170 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (991761) 67108864, degreeTerms% "11170 1;11171 -1;30485 -1;35053 -1;35279 -1;35505 -1;35708 -1;36174 -1;36271 -1;36473 -1;33556 -2;41166 -2;41576 -2;41683 -2;42107 -2;42243 -2;42487 -2;42610 -2;36409 -1;42374 -1;42931 -1;42984 -1;43082 -1;43114 -1;43180 -1;43256 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11171 B13056.71;30485 B13056.133;35053 B13056.88;35279 B13056.112;35505 B13056.89;35708 B13056.124;36174 B13056.90;36271 B13056.113;36473 B13056.91;33556 B13056.131;41166 B13056.92;41576 B13056.114;41683 B13056.93;42107 B13056.125;42243 B13056.94;42487 B13056.115;42610 B13056.95;33556 B13056.134;41166 B13056.96;41576 B13056.116;41683 B13056.97;42107 B13056.126;42243 B13056.98;42487 B13056.117;42610 B13056.99;36409 B13056.132;42374 B13056.100;42931 B13056.118;42984 B13056.101;43082 B13056.127;43114 B13056.102;43180 B13056.119;43256 B13056.103"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11176 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (127965) 8388608, degreeTerms% "11176 1;11182 -1;19277 -1;20706 -1;21209 -1;21431 -1;27997 -1;30110 -1;33705 -1;34491 -1;28000 -1;30111 -1;33706 -1;34492 -1;35737 -1;37725 -1;40485 -1;40726 -1;35057 -1;35510 -1;36180 -1;36477 -1;41152 -1;41685 -1;42245 -1;42612 -1;41172 -1;41686 -1;42247 -1;42613 -1;42362 -1;42988 -1;43116 -1;43257 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11182 B13056.71;19277 B13056.72;20706 B13056.73;21209 B13056.74;21431 B13056.75;27997 B13056.76;30110 B13056.77;33705 B13056.78;34491 B13056.79;28000 B13056.80;30111 B13056.81;33706 B13056.82;34492 B13056.83;35737 B13056.84;37725 B13056.85;40485 B13056.86;40726 B13056.87;35057 B13056.88;35510 B13056.89;36180 B13056.90;36477 B13056.91;41152 B13056.92;41685 B13056.93;42245 B13056.94;42612 B13056.95;41172 B13056.96;41686 B13056.97;42247 B13056.98;42613 B13056.99;42362 B13056.100;42988 B13056.101;43116 B13056.102;43257 B13056.103"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11176 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-5847185) 67108864, degreeTerms% "11176 1;11181 -1;19733 -1;20706 -1;21281 -1;21431 -1;29210 -1;30110 -1;34033 -1;34491 -1;29220 -1;30111 -1;34054 -1;34492 -1;37552 -1;37725 -1;40639 -1;40726 -1;35268 -1;35510 -1;36263 -1;36477 -1;41562 -1;41685 -1;42471 -1;42612 -1;41577 -1;41686 -1;42488 -1;42613 -1;42933 -1;42988 -1;43181 -1;43257 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11181 B13056.71;19733 B13056.104;20706 B13056.73;21281 B13056.105;21431 B13056.75;29210 B13056.106;30110 B13056.77;34033 B13056.107;34491 B13056.79;29220 B13056.108;30111 B13056.81;34054 B13056.109;34492 B13056.83;37552 B13056.137;37725 B13056.85;40639 B13056.155;40726 B13056.87;35268 B13056.112;35510 B13056.89;36263 B13056.113;36477 B13056.91;41562 B13056.156;41685 B13056.93;42471 B13056.157;42612 B13056.95;41577 B13056.116;41686 B13056.97;42488 B13056.117;42613 B13056.99;42933 B13056.118;42988 B13056.101;43181 B13056.119;43257 B13056.103"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11176 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1887753) 67108864, degreeTerms% "11176 1;11180 -1;20851 -1;21209 -1;21281 -1;21431 -1;33192 -1;33705 -1;34033 -1;34491 -1;33193 -1;33706 -1;34054 -1;34492 -1;40385 -1;40485 -1;40639 -1;40726 -1;35711 -1;36180 -1;36263 -1;36477 -1;42109 -1;42245 -1;42471 -1;42612 -1;42111 -1;42247 -1;42488 -1;42613 -1;43084 -1;43116 -1;43181 -1;43257 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11180 B13056.71;20851 B13056.120;21209 B13056.74;21281 B13056.105;21431 B13056.75;33192 B13056.121;33705 B13056.78;34033 B13056.107;34491 B13056.79;33193 B13056.122;33706 B13056.82;34054 B13056.109;34492 B13056.83;40385 B13056.123;40485 B13056.86;40639 B13056.155;40726 B13056.87;35711 B13056.124;36180 B13056.90;36263 B13056.113;36477 B13056.91;42109 B13056.125;42245 B13056.94;42471 B13056.157;42612 B13056.95;42111 B13056.126;42247 B13056.98;42488 B13056.117;42613 B13056.99;43084 B13056.140;43116 B13056.102;43181 B13056.119;43257 B13056.103"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11176 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1798605) 67108864, degreeTerms% "11176 1;11179 -1;26120 -1;27997 -1;29210 -1;30110 -1;33192 -1;33705 -1;34033 -1;34491 -1;29921 -1;35737 -1;37552 -1;37725 -1;40385 -1;40485 -1;40639 -1;40726 -1;33541 -1;41152 -1;41562 -1;41685 -1;42109 -1;42245 -1;42471 -1;42612 -1;36405 -1;42362 -1;42933 -1;42988 -1;43084 -1;43116 -1;43181 -1;43257 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11179 B13056.71;26120 B13056.129;27997 B13056.76;29210 B13056.106;30110 B13056.77;33192 B13056.121;33705 B13056.78;34033 B13056.107;34491 B13056.79;29921 B13056.130;35737 B13056.84;37552 B13056.137;37725 B13056.85;40385 B13056.123;40485 B13056.86;40639 B13056.155;40726 B13056.87;33541 B13056.131;41152 B13056.92;41562 B13056.156;41685 B13056.93;42109 B13056.125;42245 B13056.94;42471 B13056.157;42612 B13056.95;36405 B13056.132;42362 B13056.100;42933 B13056.118;42988 B13056.101;43084 B13056.140;43116 B13056.102;43181 B13056.119;43257 B13056.103"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11176 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (2680515) 67108864, degreeTerms% "11176 1;11178 -1;26148 -1;28000 -1;29220 -1;30111 -1;33193 -1;33706 -1;34054 -1;34492 -1;29921 -1;35737 -1;37552 -1;37725 -1;40385 -1;40485 -1;40639 -1;40726 -1;33561 -1;41172 -1;41577 -1;41686 -1;42111 -1;42247 -1;42488 -1;42613 -1;36405 -1;42362 -1;42933 -1;42988 -1;43084 -1;43116 -1;43181 -1;43257 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11178 B13056.71;26148 B13056.136;28000 B13056.80;29220 B13056.108;30111 B13056.81;33193 B13056.122;33706 B13056.82;34054 B13056.109;34492 B13056.83;29921 B13056.130;35737 B13056.84;37552 B13056.137;37725 B13056.85;40385 B13056.123;40485 B13056.86;40639 B13056.155;40726 B13056.87;33561 B13056.134;41172 B13056.96;41577 B13056.116;41686 B13056.97;42111 B13056.126;42247 B13056.98;42488 B13056.117;42613 B13056.99;36405 B13056.132;42362 B13056.100;42933 B13056.118;42988 B13056.101;43084 B13056.140;43116 B13056.102;43181 B13056.119;43257 B13056.103"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11176 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (1850669) 67108864, degreeTerms% "11176 1;11177 -1;30490 -1;35057 -1;35268 -1;35510 -1;35711 -1;36180 -1;36263 -1;36477 -1;33541 -1;41152 -1;41562 -1;41685 -1;42109 -1;42245 -1;42471 -1;42612 -1;33561 -1;41172 -1;41577 -1;41686 -1;42111 -1;42247 -1;42488 -1;42613 -1;36405 -1;42362 -1;42933 -1;42988 -1;43084 -1;43116 -1;43181 -1;43257 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11177 B13056.71;30490 B13056.133;35057 B13056.88;35268 B13056.112;35510 B13056.89;35711 B13056.124;36180 B13056.90;36263 B13056.113;36477 B13056.91;33541 B13056.131;41152 B13056.92;41562 B13056.156;41685 B13056.93;42109 B13056.125;42245 B13056.94;42471 B13056.157;42612 B13056.95;33561 B13056.134;41172 B13056.96;41577 B13056.116;41686 B13056.97;42111 B13056.126;42247 B13056.98;42488 B13056.117;42613 B13056.99;36405 B13056.132;42362 B13056.100;42933 B13056.118;42988 B13056.101;43084 B13056.140;43116 B13056.102;43181 B13056.119;43257 B13056.103"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11183 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (341925) 16777216, degreeTerms% "11183 1;11188 -1;19278 -1;20707 -1;21210 -1;21432 -1;28001 -2;30113 -2;33707 -2;34493 -2;35739 -1;37727 -1;40486 -1;40727 -1;35056 -1;35508 -1;36179 -1;36476 -1;41170 -2;41687 -2;42246 -2;42614 -2;42378 -1;42989 -1;43117 -1;43258 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11188 B13056.71;19278 B13056.72;20707 B13056.73;21210 B13056.74;21432 B13056.75;28001 B13056.76;30113 B13056.77;33707 B13056.78;34493 B13056.79;28001 B13056.80;30113 B13056.81;33707 B13056.82;34493 B13056.83;35739 B13056.84;37727 B13056.85;40486 B13056.86;40727 B13056.87;35056 B13056.88;35508 B13056.89;36179 B13056.90;36476 B13056.91;41170 B13056.92;41687 B13056.93;42246 B13056.94;42614 B13056.95;41170 B13056.96;41687 B13056.97;42246 B13056.98;42614 B13056.99;42378 B13056.100;42989 B13056.101;43117 B13056.102;43258 B13056.103"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11183 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (296377) 33554432, degreeTerms% "11183 1;11187 -1;19740 -1;20707 -1;21288 -1;21432 -1;29237 -2;30113 -2;34063 -2;34493 -2;37564 -1;37727 -1;40646 -1;40727 -1;35254 -1;35508 -1;36257 -1;36476 -1;41570 -2;41687 -2;42480 -2;42614 -2;42934 -1;42989 -1;43182 -1;43258 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11187 B13056.71;19740 B13056.104;20707 B13056.73;21288 B13056.138;21432 B13056.75;29237 B13056.106;30113 B13056.77;34063 B13056.107;34493 B13056.79;29237 B13056.108;30113 B13056.81;34063 B13056.109;34493 B13056.83;37564 B13056.110;37727 B13056.85;40646 B13056.111;40727 B13056.87;35254 B13056.112;35508 B13056.89;36257 B13056.139;36476 B13056.91;41570 B13056.156;41687 B13056.93;42480 B13056.157;42614 B13056.95;41570 B13056.149;41687 B13056.97;42480 B13056.150;42614 B13056.99;42934 B13056.118;42989 B13056.101;43182 B13056.119;43258 B13056.103"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11183 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1829893) 67108864, degreeTerms% "11183 1;11186 -1;20852 -1;21210 -1;21288 -1;21432 -1;33194 -2;33707 -2;34063 -2;34493 -2;40386 -1;40486 -1;40646 -1;40727 -1;35710 -1;36179 -1;36257 -1;36476 -1;42110 -2;42246 -2;42480 -2;42614 -2;43085 -1;43117 -1;43182 -1;43258 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11186 B13056.71;20852 B13056.120;21210 B13056.74;21288 B13056.138;21432 B13056.75;33194 B13056.121;33707 B13056.78;34063 B13056.107;34493 B13056.79;33194 B13056.122;33707 B13056.82;34063 B13056.109;34493 B13056.83;40386 B13056.123;40486 B13056.86;40646 B13056.111;40727 B13056.87;35710 B13056.124;36179 B13056.90;36257 B13056.139;36476 B13056.91;42110 B13056.125;42246 B13056.94;42480 B13056.157;42614 B13056.95;42110 B13056.126;42246 B13056.98;42480 B13056.150;42614 B13056.99;43085 B13056.127;43117 B13056.102;43182 B13056.119;43258 B13056.103"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11183 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (2909857) 67108864, degreeTerms% "11183 1;11185 -1;26150 -1;28001 -1;29237 -1;30113 -1;33194 -1;33707 -1;34063 -1;34493 -1;29938 -1;35739 -1;37564 -1;37727 -1;40386 -1;40486 -1;40646 -1;40727 -1;33557 -1;41170 -1;41570 -1;41687 -1;42110 -1;42246 -1;42480 -1;42614 -1;36410 -1;42378 -1;42934 -1;42989 -1;43085 -1;43117 -1;43182 -1;43258 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11185 B13056.128;26150 B13056.129;28001 B13056.76;29237 B13056.106;30113 B13056.77;33194 B13056.121;33707 B13056.78;34063 B13056.107;34493 B13056.79;29938 B13056.130;35739 B13056.84;37564 B13056.110;37727 B13056.85;40386 B13056.123;40486 B13056.86;40646 B13056.111;40727 B13056.87;33557 B13056.131;41170 B13056.92;41570 B13056.156;41687 B13056.93;42110 B13056.125;42246 B13056.94;42480 B13056.157;42614 B13056.95;36410 B13056.132;42378 B13056.100;42934 B13056.118;42989 B13056.101;43085 B13056.127;43117 B13056.102;43182 B13056.119;43258 B13056.103"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (2909857) 67108864, degreeTerms% "11183 1;11185 -1;26150 -1;28001 -1;29237 -1;30113 -1;33194 -1;33707 -1;34063 -1;34493 -1;29938 -1;35739 -1;37564 -1;37727 -1;40386 -1;40486 -1;40646 -1;40727 -1;33557 -1;41170 -1;41570 -1;41687 -1;42110 -1;42246 -1;42480 -1;42614 -1;36410 -1;42378 -1;42934 -1;42989 -1;43085 -1;43117 -1;43182 -1;43258 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11183 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (266479) 67108864, degreeTerms% "11183 1;11184 -1;30486 -1;35056 -1;35254 -1;35508 -1;35710 -1;36179 -1;36257 -1;36476 -1;33557 -2;41170 -2;41570 -2;41687 -2;42110 -2;42246 -2;42480 -2;42614 -2;36410 -1;42378 -1;42934 -1;42989 -1;43085 -1;43117 -1;43182 -1;43258 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11184 B13056.71;30486 B13056.133;35056 B13056.88;35254 B13056.112;35508 B13056.89;35710 B13056.124;36179 B13056.90;36257 B13056.139;36476 B13056.91;33557 B13056.131;41170 B13056.92;41570 B13056.156;41687 B13056.93;42110 B13056.125;42246 B13056.94;42480 B13056.157;42614 B13056.95;33557 B13056.134;41170 B13056.96;41570 B13056.149;41687 B13056.97;42110 B13056.126;42246 B13056.98;42480 B13056.150;42614 B13056.99;36410 B13056.132;42378 B13056.100;42934 B13056.118;42989 B13056.101;43085 B13056.127;43117 B13056.102;43182 B13056.119;43258 B13056.103"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11189 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (27845) 524288, degreeTerms% "11189 1;11195 -1;19279 -1;20709 -1;21207 -1;21433 -1;27998 -1;30114 -1;33708 -1;34494 -1;28002 -1;30116 -1;33710 -1;34495 -1;35738 -1;37729 -1;40488 -1;40730 -1;35058 -1;35511 -1;36178 -1;36479 -1;41158 -1;41690 -1;42249 -1;42618 -1;41173 -1;41691 -1;42250 -1;42619 -1;42369 -1;42990 -1;43118 -1;43259 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11195 B13056.71;19279 B13056.72;20709 B13056.73;21207 B13056.74;21433 B13056.75;27998 B13056.76;30114 B13056.77;33708 B13056.78;34494 B13056.79;28002 B13056.80;30116 B13056.81;33710 B13056.82;34495 B13056.83;35738 B13056.84;37729 B13056.85;40488 B13056.86;40730 B13056.87;35058 B13056.88;35511 B13056.89;36178 B13056.90;36479 B13056.91;41158 B13056.92;41690 B13056.93;42249 B13056.94;42618 B13056.95;41173 B13056.96;41691 B13056.97;42250 B13056.98;42619 B13056.99;42369 B13056.100;42990 B13056.101;43118 B13056.102;43259 B13056.103"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13184
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13200

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11189 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-9684771) 67108864, degreeTerms% "11189 1;11194 -1;19757 -1;20709 -1;21297 -1;21433 -1;29260 -1;30114 -1;34090 -1;34494 -1;29262 -1;30116 -1;34092 -1;34495 -1;37566 -1;37729 -1;40649 -1;40730 -1;35281 -1;35511 -1;36274 -1;36479 -1;41580 -1;41690 -1;42492 -1;42618 -1;41581 -1;41691 -1;42493 -1;42619 -1;42935 -1;42990 -1;43183 -1;43259 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11194 B13056.71;19757 B13056.104;20709 B13056.73;21297 B13056.138;21433 B13056.75;29260 B13056.106;30114 B13056.77;34090 B13056.107;34494 B13056.79;29262 B13056.108;30116 B13056.81;34092 B13056.109;34495 B13056.83;37566 B13056.110;37729 B13056.85;40649 B13056.111;40730 B13056.87;35281 B13056.112;35511 B13056.89;36274 B13056.113;36479 B13056.91;41580 B13056.114;41690 B13056.93;42492 B13056.115;42618 B13056.95;41581 B13056.116;41691 B13056.97;42493 B13056.117;42619 B13056.99;42935 B13056.118;42990 B13056.101;43183 B13056.119;43259 B13056.103"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11189 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (4750517) 67108864, degreeTerms% "11189 1;11193 -1;20835 -1;21207 -1;21297 -1;21433 -1;33195 -1;33708 -1;34090 -1;34494 -1;33197 -1;33710 -1;34092 -1;34495 -1;40388 -1;40488 -1;40649 -1;40730 -1;35701 -1;36178 -1;36274 -1;36479 -1;42093 -1;42249 -1;42492 -1;42618 -1;42113 -1;42250 -1;42493 -1;42619 -1;43073 -1;43118 -1;43183 -1;43259 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11193 B13056.71;20835 B13056.120;21207 B13056.74;21297 B13056.138;21433 B13056.75;33195 B13056.121;33708 B13056.78;34090 B13056.107;34494 B13056.79;33197 B13056.122;33710 B13056.82;34092 B13056.109;34495 B13056.83;40388 B13056.123;40488 B13056.86;40649 B13056.111;40730 B13056.87;35701 B13056.124;36178 B13056.90;36274 B13056.113;36479 B13056.91;42093 B13056.144;42249 B13056.94;42492 B13056.115;42618 B13056.95;42113 B13056.126;42250 B13056.98;42493 B13056.117;42619 B13056.99;43073 B13056.140;43118 B13056.102;43183 B13056.119;43259 B13056.103"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11189 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (3992973) 67108864, degreeTerms% "11189 1;11192 -1;26128 -1;27998 -1;29260 -1;30114 -1;33195 -1;33708 -1;34090 -1;34494 -1;29928 -1;35738 -1;37566 -1;37729 -1;40388 -1;40488 -1;40649 -1;40730 -1;33532 -1;41158 -1;41580 -1;41690 -1;42093 -1;42249 -1;42492 -1;42618 -1;36398 -1;42369 -1;42935 -1;42990 -1;43073 -1;43118 -1;43183 -1;43259 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11192 B13056.71;26128 B13056.129;27998 B13056.76;29260 B13056.106;30114 B13056.77;33195 B13056.121;33708 B13056.78;34090 B13056.107;34494 B13056.79;29928 B13056.130;35738 B13056.84;37566 B13056.110;37729 B13056.85;40388 B13056.123;40488 B13056.86;40649 B13056.111;40730 B13056.87;33532 B13056.131;41158 B13056.92;41580 B13056.114;41690 B13056.93;42093 B13056.144;42249 B13056.94;42492 B13056.115;42618 B13056.95;36398 B13056.132;42369 B13056.100;42935 B13056.118;42990 B13056.101;43073 B13056.140;43118 B13056.102;43183 B13056.119;43259 B13056.103"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11189 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-812403) 16777216, degreeTerms% "11189 1;11191 -1;26149 -1;28002 -1;29262 -1;30116 -1;33197 -1;33710 -1;34092 -1;34495 -1;29928 -1;35738 -1;37566 -1;37729 -1;40388 -1;40488 -1;40649 -1;40730 -1;33560 -1;41173 -1;41581 -1;41691 -1;42113 -1;42250 -1;42493 -1;42619 -1;36398 -1;42369 -1;42935 -1;42990 -1;43073 -1;43118 -1;43183 -1;43259 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11191 B13056.71;26149 B13056.136;28002 B13056.80;29262 B13056.108;30116 B13056.81;33197 B13056.122;33710 B13056.82;34092 B13056.109;34495 B13056.83;29928 B13056.130;35738 B13056.84;37566 B13056.110;37729 B13056.85;40388 B13056.123;40488 B13056.86;40649 B13056.111;40730 B13056.87;33560 B13056.134;41173 B13056.96;41581 B13056.116;41691 B13056.97;42113 B13056.126;42250 B13056.98;42493 B13056.117;42619 B13056.99;36398 B13056.132;42369 B13056.100;42935 B13056.118;42990 B13056.101;43073 B13056.140;43118 B13056.102;43183 B13056.119;43259 B13056.103"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11189 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (737923) 16777216, degreeTerms% "11189 1;11190 -1;30489 -1;35058 -1;35281 -1;35511 -1;35701 -1;36178 -1;36274 -1;36479 -1;33532 -1;41158 -1;41580 -1;41690 -1;42093 -1;42249 -1;42492 -1;42618 -1;33560 -1;41173 -1;41581 -1;41691 -1;42113 -1;42250 -1;42493 -1;42619 -1;36398 -1;42369 -1;42935 -1;42990 -1;43073 -1;43118 -1;43183 -1;43259 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11190 B13056.71;30489 B13056.133;35058 B13056.88;35281 B13056.112;35511 B13056.89;35701 B13056.124;36178 B13056.90;36274 B13056.113;36479 B13056.91;33532 B13056.131;41158 B13056.92;41580 B13056.114;41690 B13056.93;42093 B13056.144;42249 B13056.94;42492 B13056.115;42618 B13056.95;33560 B13056.134;41173 B13056.96;41581 B13056.116;41691 B13056.97;42113 B13056.126;42250 B13056.98;42493 B13056.117;42619 B13056.99;36398 B13056.132;42369 B13056.100;42935 B13056.118;42990 B13056.101;43073 B13056.140;43118 B13056.102;43183 B13056.119;43259 B13056.103"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11196 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-379811) 67108864, degreeTerms% "11196 1;11202 -1;19284 -1;20710 -1;21225 -1;21434 -1;28010 -1;30117 -1;33712 -1;34497 -1;28025 -1;30124 -1;33719 -1;34505 -1;35746 -1;37730 -1;40489 -1;40737 -1;35078 -1;35526 -1;36212 -1;36502 -1;41150 -1;41700 -1;42253 -1;42629 -1;41180 -1;41707 -1;42258 -1;42637 -1;42358 -1;43009 -1;43119 -1;43260 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11202 B13056.71;19284 B13056.72;20710 B13056.73;21225 B13056.74;21434 B13056.75;28010 B13056.76;30117 B13056.77;33712 B13056.78;34497 B13056.79;28025 B13056.80;30124 B13056.81;33719 B13056.82;34505 B13056.83;35746 B13056.84;37730 B13056.85;40489 B13056.86;40737 B13056.87;35078 B13056.88;35526 B13056.89;36212 B13056.90;36502 B13056.91;41150 B13056.141;41700 B13056.93;42253 B13056.94;42629 B13056.95;41180 B13056.135;41707 B13056.97;42258 B13056.142;42637 B13056.99;42358 B13056.100;43009 B13056.101;43119 B13056.102;43260 B13056.103"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11196 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3511289) 67108864, degreeTerms% "11196 1;11201 -1;19726 -1;20710 -1;21275 -1;21434 -1;29203 -1;30117 -1;34026 -1;34497 -1;29214 -1;30124 -1;34049 -1;34505 -1;37545 -1;37730 -1;40634 -1;40737 -1;35265 -1;35526 -1;36260 -1;36502 -1;41558 -1;41700 -1;42467 -1;42629 -1;41576 -1;41707 -1;42487 -1;42637 -1;42940 -1;43009 -1;43184 -1;43260 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11201 B13056.71;19726 B13056.104;20710 B13056.73;21275 B13056.105;21434 B13056.75;29203 B13056.106;30117 B13056.77;34026 B13056.107;34497 B13056.79;29214 B13056.108;30124 B13056.81;34049 B13056.109;34505 B13056.83;37545 B13056.137;37730 B13056.85;40634 B13056.155;40737 B13056.87;35265 B13056.112;35526 B13056.89;36260 B13056.113;36502 B13056.91;41558 B13056.156;41700 B13056.93;42467 B13056.157;42629 B13056.95;41576 B13056.149;41707 B13056.97;42487 B13056.150;42637 B13056.99;42940 B13056.118;43009 B13056.101;43184 B13056.119;43260 B13056.103"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11196 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-511473) 8388608, degreeTerms% "11196 1;11200 -1;20853 -1;21225 -1;21275 -1;21434 -1;33199 -1;33712 -1;34026 -1;34497 -1;33206 -1;33719 -1;34049 -1;34505 -1;40390 -1;40489 -1;40634 -1;40737 -1;35722 -1;36212 -1;36260 -1;36502 -1;42107 -1;42253 -1;42467 -1;42629 -1;42126 -1;42258 -1;42487 -1;42637 -1;43082 -1;43119 -1;43184 -1;43260 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11200 B13056.71;20853 B13056.120;21225 B13056.74;21275 B13056.105;21434 B13056.75;33199 B13056.121;33712 B13056.78;34026 B13056.107;34497 B13056.79;33206 B13056.122;33719 B13056.82;34049 B13056.109;34505 B13056.83;40390 B13056.123;40489 B13056.86;40634 B13056.155;40737 B13056.87;35722 B13056.124;36212 B13056.90;36260 B13056.113;36502 B13056.91;42107 B13056.144;42253 B13056.94;42467 B13056.157;42629 B13056.95;42126 B13056.126;42258 B13056.142;42487 B13056.150;42637 B13056.99;43082 B13056.140;43119 B13056.102;43184 B13056.119;43260 B13056.103"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11196 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-327453) 33554432, degreeTerms% "11196 1;11199 -1;26116 -1;28010 -1;29203 -1;30117 -1;33199 -1;33712 -1;34026 -1;34497 -1;29915 -1;35746 -1;37545 -1;37730 -1;40390 -1;40489 -1;40634 -1;40737 -1;33539 -1;41150 -1;41558 -1;41700 -1;42107 -1;42253 -1;42467 -1;42629 -1;36401 -1;42358 -1;42940 -1;43009 -1;43082 -1;43119 -1;43184 -1;43260 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11199 B13056.71;26116 B13056.129;28010 B13056.76;29203 B13056.106;30117 B13056.77;33199 B13056.121;33712 B13056.78;34026 B13056.107;34497 B13056.79;29915 B13056.130;35746 B13056.84;37545 B13056.137;37730 B13056.85;40390 B13056.123;40489 B13056.86;40634 B13056.155;40737 B13056.87;33539 B13056.131;41150 B13056.141;41558 B13056.156;41700 B13056.93;42107 B13056.144;42253 B13056.94;42467 B13056.157;42629 B13056.95;36401 B13056.132;42358 B13056.100;42940 B13056.118;43009 B13056.101;43082 B13056.140;43119 B13056.102;43184 B13056.119;43260 B13056.103"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11196 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-295011) 67108864, degreeTerms% "11196 1;11198 -1;26155 -1;28025 -1;29214 -1;30124 -1;33206 -1;33719 -1;34049 -1;34505 -1;29915 -1;35746 -1;37545 -1;37730 -1;40390 -1;40489 -1;40634 -1;40737 -1;33581 -1;41180 -1;41576 -1;41707 -1;42126 -1;42258 -1;42487 -1;42637 -1;36401 -1;42358 -1;42940 -1;43009 -1;43082 -1;43119 -1;43184 -1;43260 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11198 B13056.71;26155 B13056.136;28025 B13056.80;29214 B13056.108;30124 B13056.81;33206 B13056.122;33719 B13056.82;34049 B13056.109;34505 B13056.83;29915 B13056.130;35746 B13056.84;37545 B13056.137;37730 B13056.85;40390 B13056.123;40489 B13056.86;40634 B13056.155;40737 B13056.87;33581 B13056.134;41180 B13056.135;41576 B13056.149;41707 B13056.97;42126 B13056.126;42258 B13056.142;42487 B13056.150;42637 B13056.99;36401 B13056.132;42358 B13056.100;42940 B13056.118;43009 B13056.101;43082 B13056.140;43119 B13056.102;43184 B13056.119;43260 B13056.103"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11196 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-211829) 16777216, degreeTerms% "11196 1;11197 -1;30515 -1;35078 -1;35265 -1;35526 -1;35722 -1;36212 -1;36260 -1;36502 -1;33539 -1;41150 -1;41558 -1;41700 -1;42107 -1;42253 -1;42467 -1;42629 -1;33581 -1;41180 -1;41576 -1;41707 -1;42126 -1;42258 -1;42487 -1;42637 -1;36401 -1;42358 -1;42940 -1;43009 -1;43082 -1;43119 -1;43184 -1;43260 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11197 B13056.71;30515 B13056.133;35078 B13056.88;35265 B13056.112;35526 B13056.89;35722 B13056.124;36212 B13056.90;36260 B13056.113;36502 B13056.91;33539 B13056.131;41150 B13056.141;41558 B13056.156;41700 B13056.93;42107 B13056.144;42253 B13056.94;42467 B13056.157;42629 B13056.95;33581 B13056.134;41180 B13056.135;41576 B13056.149;41707 B13056.97;42126 B13056.126;42258 B13056.142;42487 B13056.150;42637 B13056.99;36401 B13056.132;42358 B13056.100;42940 B13056.118;43009 B13056.101;43082 B13056.140;43119 B13056.102;43184 B13056.119;43260 B13056.103"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11203 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1618139) 16777216, degreeTerms% "11203 1;11208 -1;19285 -1;20711 -1;21226 -1;21435 -1;28013 -2;30118 -2;33713 -2;34499 -2;35748 -1;37731 -1;40490 -1;40738 -1;35079 -1;35527 -1;36213 -1;36503 -1;41154 -2;41701 -2;42254 -2;42630 -2;42360 -1;43010 -1;43120 -1;43261 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11208 B13056.71;19285 B13056.72;20711 B13056.73;21226 B13056.74;21435 B13056.75;28013 B13056.76;30118 B13056.77;33713 B13056.78;34499 B13056.79;28013 B13056.80;30118 B13056.81;33713 B13056.82;34499 B13056.83;35748 B13056.84;37731 B13056.85;40490 B13056.86;40738 B13056.87;35079 B13056.88;35527 B13056.89;36213 B13056.90;36503 B13056.91;41154 B13056.141;41701 B13056.93;42254 B13056.143;42630 B13056.95;41154 B13056.135;41701 B13056.97;42254 B13056.142;42630 B13056.99;42360 B13056.100;43010 B13056.101;43120 B13056.102;43261 B13056.103"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11203 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1636069) 33554432, degreeTerms% "11203 1;11207 -1;19727 -1;20711 -1;21276 -1;21435 -1;29204 -2;30118 -2;34028 -2;34499 -2;37546 -1;37731 -1;40635 -1;40738 -1;35266 -1;35527 -1;36261 -1;36503 -1;41560 -2;41701 -2;42469 -2;42630 -2;42941 -1;43010 -1;43185 -1;43261 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11207 B13056.71;19727 B13056.104;20711 B13056.73;21276 B13056.105;21435 B13056.75;29204 B13056.106;30118 B13056.77;34028 B13056.107;34499 B13056.79;29204 B13056.108;30118 B13056.81;34028 B13056.109;34499 B13056.83;37546 B13056.137;37731 B13056.85;40635 B13056.155;40738 B13056.87;35266 B13056.112;35527 B13056.89;36261 B13056.113;36503 B13056.91;41560 B13056.156;41701 B13056.93;42469 B13056.157;42630 B13056.95;41560 B13056.149;41701 B13056.97;42469 B13056.150;42630 B13056.99;42941 B13056.118;43010 B13056.101;43185 B13056.119;43261 B13056.103"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11203 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (224859) 67108864, degreeTerms% "11203 1;11206 -1;20854 -1;21226 -1;21276 -1;21435 -1;33200 -2;33713 -2;34028 -2;34499 -2;40391 -1;40490 -1;40635 -1;40738 -1;35723 -1;36213 -1;36261 -1;36503 -1;42115 -2;42254 -2;42469 -2;42630 -2;43083 -1;43120 -1;43185 -1;43261 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11206 B13056.71;20854 B13056.120;21226 B13056.74;21276 B13056.105;21435 B13056.75;33200 B13056.121;33713 B13056.78;34028 B13056.107;34499 B13056.79;33200 B13056.122;33713 B13056.82;34028 B13056.109;34499 B13056.83;40391 B13056.123;40490 B13056.86;40635 B13056.155;40738 B13056.87;35723 B13056.124;36213 B13056.90;36261 B13056.113;36503 B13056.91;42115 B13056.144;42254 B13056.143;42469 B13056.157;42630 B13056.95;42115 B13056.151;42254 B13056.142;42469 B13056.150;42630 B13056.99;43083 B13056.140;43120 B13056.102;43185 B13056.119;43261 B13056.103"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11203 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (477213) 67108864, degreeTerms% "11203 1;11205 -1;26122 -1;28013 -1;29204 -1;30118 -1;33200 -1;33713 -1;34028 -1;34499 -1;29918 -1;35748 -1;37546 -1;37731 -1;40391 -1;40490 -1;40635 -1;40738 -1;33546 -1;41154 -1;41560 -1;41701 -1;42115 -1;42254 -1;42469 -1;42630 -1;36403 -1;42360 -1;42941 -1;43010 -1;43083 -1;43120 -1;43185 -1;43261 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11205 B13056.128;26122 B13056.129;28013 B13056.76;29204 B13056.106;30118 B13056.77;33200 B13056.121;33713 B13056.78;34028 B13056.107;34499 B13056.79;29918 B13056.130;35748 B13056.84;37546 B13056.137;37731 B13056.85;40391 B13056.123;40490 B13056.86;40635 B13056.155;40738 B13056.87;33546 B13056.131;41154 B13056.141;41560 B13056.156;41701 B13056.93;42115 B13056.144;42254 B13056.143;42469 B13056.157;42630 B13056.95;36403 B13056.132;42360 B13056.100;42941 B13056.118;43010 B13056.101;43083 B13056.140;43120 B13056.102;43185 B13056.119;43261 B13056.103"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (477213) 67108864, degreeTerms% "11203 1;11205 -1;26122 -1;28013 -1;29204 -1;30118 -1;33200 -1;33713 -1;34028 -1;34499 -1;29918 -1;35748 -1;37546 -1;37731 -1;40391 -1;40490 -1;40635 -1;40738 -1;33546 -1;41154 -1;41560 -1;41701 -1;42115 -1;42254 -1;42469 -1;42630 -1;36403 -1;42360 -1;42941 -1;43010 -1;43083 -1;43120 -1;43185 -1;43261 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows13200
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13216

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11203 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-5541) 67108864, degreeTerms% "11203 1;11204 -1;30516 -1;35079 -1;35266 -1;35527 -1;35723 -1;36213 -1;36261 -1;36503 -1;33546 -2;41154 -2;41560 -2;41701 -2;42115 -2;42254 -2;42469 -2;42630 -2;36403 -1;42360 -1;42941 -1;43010 -1;43083 -1;43120 -1;43185 -1;43261 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11204 B13056.71;30516 B13056.133;35079 B13056.88;35266 B13056.112;35527 B13056.89;35723 B13056.124;36213 B13056.90;36261 B13056.113;36503 B13056.91;33546 B13056.131;41154 B13056.141;41560 B13056.156;41701 B13056.93;42115 B13056.144;42254 B13056.143;42469 B13056.157;42630 B13056.95;33546 B13056.134;41154 B13056.135;41560 B13056.149;41701 B13056.97;42115 B13056.151;42254 B13056.142;42469 B13056.150;42630 B13056.99;36403 B13056.132;42360 B13056.100;42941 B13056.118;43010 B13056.101;43083 B13056.140;43120 B13056.102;43185 B13056.119;43261 B13056.103"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11209 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1890977) 33554432, degreeTerms% "11209 1;11215 -1;19286 -1;20712 -1;21227 -1;21436 -1;28014 -1;30120 -1;33714 -1;34500 -1;28026 -1;30126 -1;33720 -1;34506 -1;35750 -1;37733 -1;40491 -1;40739 -1;35075 -1;35523 -1;36210 -1;36498 -1;41154 -1;41702 -1;42254 -1;42631 -1;41182 -1;41708 -1;42259 -1;42638 -1;42366 -1;43011 -1;43121 -1;43262 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11215 B13056.71;19286 B13056.72;20712 B13056.73;21227 B13056.74;21436 B13056.75;28014 B13056.76;30120 B13056.77;33714 B13056.78;34500 B13056.79;28026 B13056.80;30126 B13056.81;33720 B13056.82;34506 B13056.83;35750 B13056.84;37733 B13056.85;40491 B13056.86;40739 B13056.87;35075 B13056.88;35523 B13056.89;36210 B13056.90;36498 B13056.91;41154 B13056.92;41702 B13056.93;42254 B13056.94;42631 B13056.95;41182 B13056.135;41708 B13056.97;42259 B13056.98;42638 B13056.99;42366 B13056.100;43011 B13056.101;43121 B13056.102;43262 B13056.103"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11209 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-413789) 67108864, degreeTerms% "11209 1;11214 -1;19728 -1;20712 -1;21277 -1;21436 -1;29206 -1;30120 -1;34029 -1;34500 -1;29216 -1;30126 -1;34050 -1;34506 -1;37548 -1;37733 -1;40636 -1;40739 -1;35252 -1;35523 -1;36253 -1;36498 -1;41559 -1;41702 -1;42468 -1;42631 -1;41569 -1;41708 -1;42479 -1;42638 -1;42942 -1;43011 -1;43186 -1;43262 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11214 B13056.71;19728 B13056.104;20712 B13056.73;21277 B13056.138;21436 B13056.75;29206 B13056.106;30120 B13056.77;34029 B13056.107;34500 B13056.79;29216 B13056.108;30126 B13056.81;34050 B13056.109;34506 B13056.83;37548 B13056.137;37733 B13056.85;40636 B13056.155;40739 B13056.87;35252 B13056.112;35523 B13056.89;36253 B13056.139;36498 B13056.91;41559 B13056.156;41702 B13056.93;42468 B13056.157;42631 B13056.95;41569 B13056.149;41708 B13056.97;42479 B13056.150;42638 B13056.99;42942 B13056.118;43011 B13056.101;43186 B13056.119;43262 B13056.103"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11209 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-236753) 8388608, degreeTerms% "11209 1;11213 -1;20855 -1;21227 -1;21277 -1;21436 -1;33201 -1;33714 -1;34029 -1;34500 -1;33207 -1;33720 -1;34050 -1;34506 -1;40392 -1;40491 -1;40636 -1;40739 -1;35720 -1;36210 -1;36253 -1;36498 -1;42110 -1;42254 -1;42468 -1;42631 -1;42124 -1;42259 -1;42479 -1;42638 -1;43085 -1;43121 -1;43186 -1;43262 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11213 B13056.71;20855 B13056.120;21227 B13056.74;21277 B13056.138;21436 B13056.75;33201 B13056.121;33714 B13056.78;34029 B13056.107;34500 B13056.79;33207 B13056.122;33720 B13056.82;34050 B13056.109;34506 B13056.83;40392 B13056.123;40491 B13056.86;40636 B13056.155;40739 B13056.87;35720 B13056.124;36210 B13056.90;36253 B13056.139;36498 B13056.91;42110 B13056.144;42254 B13056.94;42468 B13056.157;42631 B13056.95;42124 B13056.126;42259 B13056.98;42479 B13056.150;42638 B13056.99;43085 B13056.140;43121 B13056.102;43186 B13056.119;43262 B13056.103"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11209 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (150903) 33554432, degreeTerms% "11209 1;11212 -1;26124 -1;28014 -1;29206 -1;30120 -1;33201 -1;33714 -1;34029 -1;34500 -1;29923 -1;35750 -1;37548 -1;37733 -1;40392 -1;40491 -1;40636 -1;40739 -1;33542 -1;41154 -1;41559 -1;41702 -1;42110 -1;42254 -1;42468 -1;42631 -1;36406 -1;42366 -1;42942 -1;43011 -1;43085 -1;43121 -1;43186 -1;43262 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11212 B13056.71;26124 B13056.129;28014 B13056.76;29206 B13056.106;30120 B13056.77;33201 B13056.121;33714 B13056.78;34029 B13056.107;34500 B13056.79;29923 B13056.130;35750 B13056.84;37548 B13056.137;37733 B13056.85;40392 B13056.123;40491 B13056.86;40636 B13056.155;40739 B13056.87;33542 B13056.131;41154 B13056.92;41559 B13056.156;41702 B13056.93;42110 B13056.144;42254 B13056.94;42468 B13056.157;42631 B13056.95;36406 B13056.132;42366 B13056.100;42942 B13056.118;43011 B13056.101;43085 B13056.140;43121 B13056.102;43186 B13056.119;43262 B13056.103"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11209 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-37361) 33554432, degreeTerms% "11209 1;11211 -1;26157 -1;28026 -1;29216 -1;30126 -1;33207 -1;33720 -1;34050 -1;34506 -1;29923 -1;35750 -1;37548 -1;37733 -1;40392 -1;40491 -1;40636 -1;40739 -1;33567 -1;41182 -1;41569 -1;41708 -1;42124 -1;42259 -1;42479 -1;42638 -1;36406 -1;42366 -1;42942 -1;43011 -1;43085 -1;43121 -1;43186 -1;43262 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11211 B13056.71;26157 B13056.136;28026 B13056.80;29216 B13056.108;30126 B13056.81;33207 B13056.122;33720 B13056.82;34050 B13056.109;34506 B13056.83;29923 B13056.130;35750 B13056.84;37548 B13056.137;37733 B13056.85;40392 B13056.123;40491 B13056.86;40636 B13056.155;40739 B13056.87;33567 B13056.134;41182 B13056.135;41569 B13056.149;41708 B13056.97;42124 B13056.126;42259 B13056.98;42479 B13056.150;42638 B13056.99;36406 B13056.132;42366 B13056.100;42942 B13056.118;43011 B13056.101;43085 B13056.140;43121 B13056.102;43186 B13056.119;43262 B13056.103"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11209 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-128519) 67108864, degreeTerms% "11209 1;11210 -1;30496 -1;35075 -1;35252 -1;35523 -1;35720 -1;36210 -1;36253 -1;36498 -1;33542 -1;41154 -1;41559 -1;41702 -1;42110 -1;42254 -1;42468 -1;42631 -1;33567 -1;41182 -1;41569 -1;41708 -1;42124 -1;42259 -1;42479 -1;42638 -1;36406 -1;42366 -1;42942 -1;43011 -1;43085 -1;43121 -1;43186 -1;43262 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11210 B13056.71;30496 B13056.133;35075 B13056.88;35252 B13056.112;35523 B13056.89;35720 B13056.124;36210 B13056.90;36253 B13056.139;36498 B13056.91;33542 B13056.131;41154 B13056.92;41559 B13056.156;41702 B13056.93;42110 B13056.144;42254 B13056.94;42468 B13056.157;42631 B13056.95;33567 B13056.134;41182 B13056.135;41569 B13056.149;41708 B13056.97;42124 B13056.126;42259 B13056.98;42479 B13056.150;42638 B13056.99;36406 B13056.132;42366 B13056.100;42942 B13056.118;43011 B13056.101;43085 B13056.140;43121 B13056.102;43186 B13056.119;43262 B13056.103"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11216 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2555601) 67108864, degreeTerms% "11216 1;11222 -1;19287 -1;20713 -1;21219 -1;21437 -1;28011 -1;30121 -1;33715 -1;34501 -1;28027 -1;30129 -1;33723 -1;34508 -1;35747 -1;37735 -1;40493 -1;40743 -1;35080 -1;35528 -1;36206 -1;36505 -1;41151 -1;41705 -1;42256 -1;42635 -1;41181 -1;41712 -1;42264 -1;42643 -1;42359 -1;43012 -1;43122 -1;43263 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11222 B13056.71;19287 B13056.72;20713 B13056.73;21219 B13056.74;21437 B13056.75;28011 B13056.76;30121 B13056.77;33715 B13056.78;34501 B13056.79;28027 B13056.80;30129 B13056.81;33723 B13056.82;34508 B13056.83;35747 B13056.84;37735 B13056.85;40493 B13056.86;40743 B13056.87;35080 B13056.88;35528 B13056.89;36206 B13056.90;36505 B13056.91;41151 B13056.92;41705 B13056.93;42256 B13056.94;42635 B13056.95;41181 B13056.135;41712 B13056.97;42264 B13056.142;42643 B13056.99;42359 B13056.100;43012 B13056.101;43122 B13056.102;43263 B13056.103"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11216 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-134883) 33554432, degreeTerms% "11216 1;11221 -1;19734 -1;20713 -1;21279 -1;21437 -1;29211 -1;30121 -1;34034 -1;34501 -1;29223 -1;30129 -1;34057 -1;34508 -1;37553 -1;37735 -1;40641 -1;40743 -1;35271 -1;35528 -1;36264 -1;36505 -1;41564 -1;41705 -1;42474 -1;42635 -1;41579 -1;41712 -1;42491 -1;42643 -1;42946 -1;43012 -1;43187 -1;43263 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11221 B13056.71;19734 B13056.104;20713 B13056.73;21279 B13056.138;21437 B13056.75;29211 B13056.106;30121 B13056.77;34034 B13056.107;34501 B13056.79;29223 B13056.108;30129 B13056.81;34057 B13056.109;34508 B13056.83;37553 B13056.137;37735 B13056.85;40641 B13056.155;40743 B13056.87;35271 B13056.112;35528 B13056.89;36264 B13056.139;36505 B13056.91;41564 B13056.156;41705 B13056.93;42474 B13056.157;42635 B13056.95;41579 B13056.149;41712 B13056.97;42491 B13056.150;42643 B13056.99;42946 B13056.118;43012 B13056.101;43187 B13056.119;43263 B13056.103"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11216 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-805259) 33554432, degreeTerms% "11216 1;11220 -1;20836 -1;21219 -1;21279 -1;21437 -1;33202 -1;33715 -1;34034 -1;34501 -1;33210 -1;33723 -1;34057 -1;34508 -1;40394 -1;40493 -1;40641 -1;40743 -1;35705 -1;36206 -1;36264 -1;36505 -1;42091 -1;42256 -1;42474 -1;42635 -1;42128 -1;42264 -1;42491 -1;42643 -1;43069 -1;43122 -1;43187 -1;43263 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11220 B13056.71;20836 B13056.120;21219 B13056.74;21279 B13056.138;21437 B13056.75;33202 B13056.121;33715 B13056.78;34034 B13056.107;34501 B13056.79;33210 B13056.122;33723 B13056.82;34057 B13056.109;34508 B13056.83;40394 B13056.123;40493 B13056.86;40641 B13056.155;40743 B13056.87;35705 B13056.124;36206 B13056.90;36264 B13056.139;36505 B13056.91;42091 B13056.144;42256 B13056.94;42474 B13056.157;42635 B13056.95;42128 B13056.126;42264 B13056.142;42491 B13056.150;42643 B13056.99;43069 B13056.140;43122 B13056.102;43187 B13056.119;43263 B13056.103"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11216 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-36113) 16777216, degreeTerms% "11216 1;11219 -1;26117 -1;28011 -1;29211 -1;30121 -1;33202 -1;33715 -1;34034 -1;34501 -1;29916 -1;35747 -1;37553 -1;37735 -1;40394 -1;40493 -1;40641 -1;40743 -1;33530 -1;41151 -1;41564 -1;41705 -1;42091 -1;42256 -1;42474 -1;42635 -1;36395 -1;42359 -1;42946 -1;43012 -1;43069 -1;43122 -1;43187 -1;43263 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11219 B13056.71;26117 B13056.129;28011 B13056.76;29211 B13056.106;30121 B13056.77;33202 B13056.121;33715 B13056.78;34034 B13056.107;34501 B13056.79;29916 B13056.130;35747 B13056.84;37553 B13056.137;37735 B13056.85;40394 B13056.123;40493 B13056.86;40641 B13056.155;40743 B13056.87;33530 B13056.131;41151 B13056.92;41564 B13056.156;41705 B13056.93;42091 B13056.144;42256 B13056.94;42474 B13056.157;42635 B13056.95;36395 B13056.132;42359 B13056.100;42946 B13056.118;43012 B13056.101;43069 B13056.140;43122 B13056.102;43187 B13056.119;43263 B13056.103"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11216 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (181051) 33554432, degreeTerms% "11216 1;11218 -1;26156 -1;28027 -1;29223 -1;30129 -1;33210 -1;33723 -1;34057 -1;34508 -1;29916 -1;35747 -1;37553 -1;37735 -1;40394 -1;40493 -1;40641 -1;40743 -1;33579 -1;41181 -1;41579 -1;41712 -1;42128 -1;42264 -1;42491 -1;42643 -1;36395 -1;42359 -1;42946 -1;43012 -1;43069 -1;43122 -1;43187 -1;43263 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11218 B13056.71;26156 B13056.136;28027 B13056.80;29223 B13056.108;30129 B13056.81;33210 B13056.122;33723 B13056.82;34057 B13056.109;34508 B13056.83;29916 B13056.130;35747 B13056.84;37553 B13056.137;37735 B13056.85;40394 B13056.123;40493 B13056.86;40641 B13056.155;40743 B13056.87;33579 B13056.134;41181 B13056.135;41579 B13056.149;41712 B13056.97;42128 B13056.126;42264 B13056.142;42491 B13056.150;42643 B13056.99;36395 B13056.132;42359 B13056.100;42946 B13056.118;43012 B13056.101;43069 B13056.140;43122 B13056.102;43187 B13056.119;43263 B13056.103"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11216 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2050505) 33554432, degreeTerms% "11216 1;11217 -1;30511 -1;35080 -1;35271 -1;35528 -1;35705 -1;36206 -1;36264 -1;36505 -1;33530 -1;41151 -1;41564 -1;41705 -1;42091 -1;42256 -1;42474 -1;42635 -1;33579 -1;41181 -1;41579 -1;41712 -1;42128 -1;42264 -1;42491 -1;42643 -1;36395 -1;42359 -1;42946 -1;43012 -1;43069 -1;43122 -1;43187 -1;43263 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11217 B13056.71;30511 B13056.133;35080 B13056.88;35271 B13056.112;35528 B13056.89;35705 B13056.124;36206 B13056.90;36264 B13056.139;36505 B13056.91;33530 B13056.131;41151 B13056.92;41564 B13056.156;41705 B13056.93;42091 B13056.144;42256 B13056.94;42474 B13056.157;42635 B13056.95;33579 B13056.134;41181 B13056.135;41579 B13056.149;41712 B13056.97;42128 B13056.126;42264 B13056.142;42491 B13056.150;42643 B13056.99;36395 B13056.132;42359 B13056.100;42946 B13056.118;43012 B13056.101;43069 B13056.140;43122 B13056.102;43187 B13056.119;43263 B13056.103"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11223 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2569837) 33554432, degreeTerms% "11223 1;11229 -1;19288 -1;20714 -1;21220 -1;21438 -1;28015 -1;30123 -1;33717 -1;34503 -1;28018 -1;30127 -1;33721 -1;34507 -1;35749 -1;37737 -1;40494 -1;40744 -1;35081 -1;35529 -1;36207 -1;36506 -1;41155 -1;41706 -1;42257 -1;42636 -1;41164 -1;41711 -1;42263 -1;42642 -1;42361 -1;43013 -1;43123 -1;43264 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11229 B13056.71;19288 B13056.72;20714 B13056.73;21220 B13056.158;21438 B13056.75;28015 B13056.76;30123 B13056.77;33717 B13056.78;34503 B13056.79;28018 B13056.80;30127 B13056.81;33721 B13056.82;34507 B13056.83;35749 B13056.84;37737 B13056.85;40494 B13056.86;40744 B13056.87;35081 B13056.88;35529 B13056.89;36207 B13056.159;36506 B13056.91;41155 B13056.141;41706 B13056.93;42257 B13056.94;42636 B13056.95;41164 B13056.96;41711 B13056.97;42263 B13056.142;42642 B13056.99;42361 B13056.100;43013 B13056.101;43123 B13056.102;43264 B13056.103"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11223 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-5770809) 67108864, degreeTerms% "11223 1;11228 -1;19735 -1;20714 -1;21280 -1;21438 -1;29213 -1;30123 -1;34036 -1;34503 -1;29221 -1;30127 -1;34055 -1;34507 -1;37555 -1;37737 -1;40642 -1;40744 -1;35272 -1;35529 -1;36265 -1;36506 -1;41565 -1;41706 -1;42475 -1;42636 -1;41578 -1;41711 -1;42490 -1;42642 -1;42947 -1;43013 -1;43188 -1;43264 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11228 B13056.71;19735 B13056.104;20714 B13056.73;21280 B13056.138;21438 B13056.75;29213 B13056.106;30123 B13056.77;34036 B13056.107;34503 B13056.79;29221 B13056.108;30127 B13056.81;34055 B13056.109;34507 B13056.83;37555 B13056.137;37737 B13056.85;40642 B13056.155;40744 B13056.87;35272 B13056.112;35529 B13056.89;36265 B13056.139;36506 B13056.91;41565 B13056.156;41706 B13056.93;42475 B13056.157;42636 B13056.95;41578 B13056.149;41711 B13056.97;42490 B13056.150;42642 B13056.99;42947 B13056.118;43013 B13056.101;43188 B13056.119;43264 B13056.103"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11223 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-181295) 33554432, degreeTerms% "11223 1;11227 -1;20837 -1;21220 -1;21280 -1;21438 -1;33204 -1;33717 -1;34036 -1;34503 -1;33208 -1;33721 -1;34055 -1;34507 -1;40395 -1;40494 -1;40642 -1;40744 -1;35706 -1;36207 -1;36265 -1;36506 -1;42112 -1;42257 -1;42475 -1;42636 -1;42100 -1;42263 -1;42490 -1;42642 -1;43072 -1;43123 -1;43188 -1;43264 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11227 B13056.71;20837 B13056.152;21220 B13056.158;21280 B13056.138;21438 B13056.75;33204 B13056.121;33717 B13056.78;34036 B13056.107;34503 B13056.79;33208 B13056.122;33721 B13056.82;34055 B13056.109;34507 B13056.83;40395 B13056.123;40494 B13056.86;40642 B13056.155;40744 B13056.87;35706 B13056.153;36207 B13056.159;36265 B13056.139;36506 B13056.91;42112 B13056.144;42257 B13056.94;42475 B13056.157;42636 B13056.95;42100 B13056.151;42263 B13056.142;42490 B13056.150;42642 B13056.99;43072 B13056.154;43123 B13056.102;43188 B13056.119;43264 B13056.103"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13216
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13232

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11223 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (971387) 67108864, degreeTerms% "11223 1;11226 -1;26123 -1;28015 -1;29213 -1;30123 -1;33204 -1;33717 -1;34036 -1;34503 -1;29919 -1;35749 -1;37555 -1;37737 -1;40395 -1;40494 -1;40642 -1;40744 -1;33545 -1;41155 -1;41565 -1;41706 -1;42112 -1;42257 -1;42475 -1;42636 -1;36397 -1;42361 -1;42947 -1;43013 -1;43072 -1;43123 -1;43188 -1;43264 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11226 B13056.71;26123 B13056.129;28015 B13056.76;29213 B13056.106;30123 B13056.77;33204 B13056.121;33717 B13056.78;34036 B13056.107;34503 B13056.79;29919 B13056.130;35749 B13056.84;37555 B13056.137;37737 B13056.85;40395 B13056.123;40494 B13056.86;40642 B13056.155;40744 B13056.87;33545 B13056.131;41155 B13056.141;41565 B13056.156;41706 B13056.93;42112 B13056.144;42257 B13056.94;42475 B13056.157;42636 B13056.95;36397 B13056.160;42361 B13056.100;42947 B13056.118;43013 B13056.101;43072 B13056.154;43123 B13056.102;43188 B13056.119;43264 B13056.103"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11223 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (60983) 33554432, degreeTerms% "11223 1;11225 -1;26130 -1;28018 -1;29221 -1;30127 -1;33208 -1;33721 -1;34055 -1;34507 -1;29919 -1;35749 -1;37555 -1;37737 -1;40395 -1;40494 -1;40642 -1;40744 -1;33537 -1;41164 -1;41578 -1;41711 -1;42100 -1;42263 -1;42490 -1;42642 -1;36397 -1;42361 -1;42947 -1;43013 -1;43072 -1;43123 -1;43188 -1;43264 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11225 B13056.71;26130 B13056.136;28018 B13056.80;29221 B13056.108;30127 B13056.81;33208 B13056.122;33721 B13056.82;34055 B13056.109;34507 B13056.83;29919 B13056.130;35749 B13056.84;37555 B13056.137;37737 B13056.85;40395 B13056.123;40494 B13056.86;40642 B13056.155;40744 B13056.87;33537 B13056.134;41164 B13056.96;41578 B13056.149;41711 B13056.97;42100 B13056.151;42263 B13056.142;42490 B13056.150;42642 B13056.99;36397 B13056.160;42361 B13056.100;42947 B13056.118;43013 B13056.101;43072 B13056.154;43123 B13056.102;43188 B13056.119;43264 B13056.103"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11223 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (1434093) 67108864, degreeTerms% "11223 1;11224 -1;30513 -1;35081 -1;35272 -1;35529 -1;35706 -1;36207 -1;36265 -1;36506 -1;33545 -1;41155 -1;41565 -1;41706 -1;42112 -1;42257 -1;42475 -1;42636 -1;33537 -1;41164 -1;41578 -1;41711 -1;42100 -1;42263 -1;42490 -1;42642 -1;36397 -1;42361 -1;42947 -1;43013 -1;43072 -1;43123 -1;43188 -1;43264 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11224 B13056.71;30513 B13056.161;35081 B13056.88;35272 B13056.112;35529 B13056.89;35706 B13056.153;36207 B13056.159;36265 B13056.139;36506 B13056.91;33545 B13056.131;41155 B13056.141;41565 B13056.156;41706 B13056.93;42112 B13056.144;42257 B13056.94;42475 B13056.157;42636 B13056.95;33537 B13056.134;41164 B13056.96;41578 B13056.149;41711 B13056.97;42100 B13056.151;42263 B13056.142;42490 B13056.150;42642 B13056.99;36397 B13056.160;42361 B13056.100;42947 B13056.118;43013 B13056.101;43072 B13056.154;43123 B13056.102;43188 B13056.119;43264 B13056.103"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11230 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2989929) 67108864, degreeTerms% "11230 1;11235 -1;19289 -1;20715 -1;21228 -1;21439 -1;28028 -2;30135 -2;33725 -2;34510 -2;35756 -1;37742 -1;40495 -1;40745 -1;35074 -1;35521 -1;36209 -1;36497 -1;41180 -2;41713 -2;42258 -2;42644 -2;42388 -1;43014 -1;43124 -1;43265 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11235 B13056.71;19289 B13056.72;20715 B13056.73;21228 B13056.74;21439 B13056.75;28028 B13056.76;30135 B13056.77;33725 B13056.78;34510 B13056.79;28028 B13056.80;30135 B13056.81;33725 B13056.82;34510 B13056.83;35756 B13056.84;37742 B13056.85;40495 B13056.86;40745 B13056.87;35074 B13056.88;35521 B13056.89;36209 B13056.90;36497 B13056.91;41180 B13056.92;41713 B13056.93;42258 B13056.94;42644 B13056.95;41180 B13056.96;41713 B13056.97;42258 B13056.98;42644 B13056.99;42388 B13056.100;43014 B13056.101;43124 B13056.102;43265 B13056.103"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11230 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (86069) 67108864, degreeTerms% "11230 1;11234 -1;19736 -1;20715 -1;21282 -1;21439 -1;29233 -2;30135 -2;34059 -2;34510 -2;37563 -1;37742 -1;40645 -1;40745 -1;35250 -1;35521 -1;36251 -1;36497 -1;41568 -2;41713 -2;42478 -2;42644 -2;42948 -1;43014 -1;43189 -1;43265 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11234 B13056.71;19736 B13056.104;20715 B13056.73;21282 B13056.138;21439 B13056.75;29233 B13056.106;30135 B13056.77;34059 B13056.107;34510 B13056.79;29233 B13056.108;30135 B13056.81;34059 B13056.109;34510 B13056.83;37563 B13056.137;37742 B13056.85;40645 B13056.155;40745 B13056.87;35250 B13056.112;35521 B13056.89;36251 B13056.139;36497 B13056.91;41568 B13056.156;41713 B13056.93;42478 B13056.157;42644 B13056.95;41568 B13056.149;41713 B13056.97;42478 B13056.150;42644 B13056.99;42948 B13056.118;43014 B13056.101;43189 B13056.119;43265 B13056.103"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11230 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-332967) 8388608, degreeTerms% "11230 1;11233 -1;20856 -1;21228 -1;21282 -1;21439 -1;33212 -2;33725 -2;34059 -2;34510 -2;40398 -1;40495 -1;40645 -1;40745 -1;35719 -1;36209 -1;36251 -1;36497 -1;42123 -2;42258 -2;42478 -2;42644 -2;43086 -1;43124 -1;43189 -1;43265 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11233 B13056.71;20856 B13056.120;21228 B13056.74;21282 B13056.138;21439 B13056.75;33212 B13056.121;33725 B13056.78;34059 B13056.107;34510 B13056.79;33212 B13056.122;33725 B13056.82;34059 B13056.109;34510 B13056.83;40398 B13056.123;40495 B13056.86;40645 B13056.155;40745 B13056.87;35719 B13056.124;36209 B13056.90;36251 B13056.139;36497 B13056.91;42123 B13056.125;42258 B13056.94;42478 B13056.157;42644 B13056.95;42123 B13056.126;42258 B13056.98;42478 B13056.150;42644 B13056.99;43086 B13056.140;43124 B13056.102;43189 B13056.119;43265 B13056.103"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11230 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-496997) 67108864, degreeTerms% "11230 1;11232 -1;26160 -1;28028 -1;29233 -1;30135 -1;33212 -1;33725 -1;34059 -1;34510 -1;29941 -1;35756 -1;37563 -1;37742 -1;40398 -1;40495 -1;40645 -1;40745 -1;33563 -1;41180 -1;41568 -1;41713 -1;42123 -1;42258 -1;42478 -1;42644 -1;36412 -1;42388 -1;42948 -1;43014 -1;43086 -1;43124 -1;43189 -1;43265 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11232 B13056.128;26160 B13056.129;28028 B13056.76;29233 B13056.106;30135 B13056.77;33212 B13056.121;33725 B13056.78;34059 B13056.107;34510 B13056.79;29941 B13056.130;35756 B13056.84;37563 B13056.137;37742 B13056.85;40398 B13056.123;40495 B13056.86;40645 B13056.155;40745 B13056.87;33563 B13056.131;41180 B13056.92;41568 B13056.156;41713 B13056.93;42123 B13056.125;42258 B13056.94;42478 B13056.157;42644 B13056.95;36412 B13056.132;42388 B13056.100;42948 B13056.118;43014 B13056.101;43086 B13056.140;43124 B13056.102;43189 B13056.119;43265 B13056.103"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-496997) 67108864, degreeTerms% "11230 1;11232 -1;26160 -1;28028 -1;29233 -1;30135 -1;33212 -1;33725 -1;34059 -1;34510 -1;29941 -1;35756 -1;37563 -1;37742 -1;40398 -1;40495 -1;40645 -1;40745 -1;33563 -1;41180 -1;41568 -1;41713 -1;42123 -1;42258 -1;42478 -1;42644 -1;36412 -1;42388 -1;42948 -1;43014 -1;43086 -1;43124 -1;43189 -1;43265 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11230 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1058929) 67108864, degreeTerms% "11230 1;11231 -1;30492 -1;35074 -1;35250 -1;35521 -1;35719 -1;36209 -1;36251 -1;36497 -1;33563 -2;41180 -2;41568 -2;41713 -2;42123 -2;42258 -2;42478 -2;42644 -2;36412 -1;42388 -1;42948 -1;43014 -1;43086 -1;43124 -1;43189 -1;43265 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11231 B13056.71;30492 B13056.133;35074 B13056.88;35250 B13056.112;35521 B13056.89;35719 B13056.124;36209 B13056.90;36251 B13056.139;36497 B13056.91;33563 B13056.131;41180 B13056.92;41568 B13056.156;41713 B13056.93;42123 B13056.125;42258 B13056.94;42478 B13056.157;42644 B13056.95;33563 B13056.134;41180 B13056.96;41568 B13056.149;41713 B13056.97;42123 B13056.126;42258 B13056.98;42478 B13056.150;42644 B13056.99;36412 B13056.132;42388 B13056.100;42948 B13056.118;43014 B13056.101;43086 B13056.140;43124 B13056.102;43189 B13056.119;43265 B13056.103"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11236 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1351321) 16777216, degreeTerms% "11236 1;11242 -1;19290 -1;20717 -1;21221 -1;21440 -1;28019 -1;30136 -1;33726 -1;34511 -1;28029 -1;30138 -1;33728 -1;34512 -1;35755 -1;37744 -1;40497 -1;40748 -1;35076 -1;35524 -1;36205 -1;36500 -1;41162 -1;41716 -1;42261 -1;42648 -1;41183 -1;41717 -1;42262 -1;42649 -1;42373 -1;43015 -1;43125 -1;43266 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11242 B13056.71;19290 B13056.72;20717 B13056.73;21221 B13056.74;21440 B13056.75;28019 B13056.76;30136 B13056.77;33726 B13056.78;34511 B13056.79;28029 B13056.80;30138 B13056.81;33728 B13056.82;34512 B13056.83;35755 B13056.84;37744 B13056.85;40497 B13056.86;40748 B13056.87;35076 B13056.88;35524 B13056.89;36205 B13056.90;36500 B13056.91;41162 B13056.92;41716 B13056.93;42261 B13056.94;42648 B13056.95;41183 B13056.96;41717 B13056.97;42262 B13056.98;42649 B13056.99;42373 B13056.100;43015 B13056.101;43125 B13056.102;43266 B13056.103"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11236 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1570667) 33554432, degreeTerms% "11236 1;11241 -1;19741 -1;20717 -1;21285 -1;21440 -1;29238 -1;30136 -1;34064 -1;34511 -1;29240 -1;30138 -1;34066 -1;34512 -1;37565 -1;37744 -1;40648 -1;40748 -1;35256 -1;35524 -1;36256 -1;36500 -1;41572 -1;41716 -1;42483 -1;42648 -1;41573 -1;41717 -1;42484 -1;42649 -1;42950 -1;43015 -1;43190 -1;43266 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11241 B13056.71;19741 B13056.104;20717 B13056.73;21285 B13056.138;21440 B13056.75;29238 B13056.106;30136 B13056.77;34064 B13056.107;34511 B13056.79;29240 B13056.108;30138 B13056.81;34066 B13056.109;34512 B13056.83;37565 B13056.137;37744 B13056.85;40648 B13056.155;40748 B13056.87;35256 B13056.112;35524 B13056.89;36256 B13056.139;36500 B13056.91;41572 B13056.156;41716 B13056.93;42483 B13056.157;42648 B13056.95;41573 B13056.149;41717 B13056.97;42484 B13056.150;42649 B13056.99;42950 B13056.118;43015 B13056.101;43190 B13056.119;43266 B13056.103"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11236 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-4035549) 67108864, degreeTerms% "11236 1;11240 -1;20838 -1;21221 -1;21285 -1;21440 -1;33213 -1;33726 -1;34064 -1;34511 -1;33215 -1;33728 -1;34066 -1;34512 -1;40400 -1;40497 -1;40648 -1;40748 -1;35704 -1;36205 -1;36256 -1;36500 -1;42094 -1;42261 -1;42483 -1;42648 -1;42125 -1;42262 -1;42484 -1;42649 -1;43074 -1;43125 -1;43190 -1;43266 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11240 B13056.71;20838 B13056.120;21221 B13056.74;21285 B13056.138;21440 B13056.75;33213 B13056.121;33726 B13056.78;34064 B13056.107;34511 B13056.79;33215 B13056.122;33728 B13056.82;34066 B13056.109;34512 B13056.83;40400 B13056.123;40497 B13056.86;40648 B13056.155;40748 B13056.87;35704 B13056.124;36205 B13056.90;36256 B13056.139;36500 B13056.91;42094 B13056.144;42261 B13056.94;42483 B13056.157;42648 B13056.95;42125 B13056.151;42262 B13056.98;42484 B13056.150;42649 B13056.99;43074 B13056.140;43125 B13056.102;43190 B13056.119;43266 B13056.103"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11236 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (2449217) 67108864, degreeTerms% "11236 1;11239 -1;26132 -1;28019 -1;29238 -1;30136 -1;33213 -1;33726 -1;34064 -1;34511 -1;29930 -1;35755 -1;37565 -1;37744 -1;40400 -1;40497 -1;40648 -1;40748 -1;33533 -1;41162 -1;41572 -1;41716 -1;42094 -1;42261 -1;42483 -1;42648 -1;36399 -1;42373 -1;42950 -1;43015 -1;43074 -1;43125 -1;43190 -1;43266 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11239 B13056.71;26132 B13056.129;28019 B13056.76;29238 B13056.106;30136 B13056.77;33213 B13056.121;33726 B13056.78;34064 B13056.107;34511 B13056.79;29930 B13056.130;35755 B13056.84;37565 B13056.137;37744 B13056.85;40400 B13056.123;40497 B13056.86;40648 B13056.155;40748 B13056.87;33533 B13056.131;41162 B13056.92;41572 B13056.156;41716 B13056.93;42094 B13056.144;42261 B13056.94;42483 B13056.157;42648 B13056.95;36399 B13056.132;42373 B13056.100;42950 B13056.118;43015 B13056.101;43074 B13056.140;43125 B13056.102;43190 B13056.119;43266 B13056.103"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11236 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (139783) 8388608, degreeTerms% "11236 1;11238 -1;26159 -1;28029 -1;29240 -1;30138 -1;33215 -1;33728 -1;34066 -1;34512 -1;29930 -1;35755 -1;37565 -1;37744 -1;40400 -1;40497 -1;40648 -1;40748 -1;33566 -1;41183 -1;41573 -1;41717 -1;42125 -1;42262 -1;42484 -1;42649 -1;36399 -1;42373 -1;42950 -1;43015 -1;43074 -1;43125 -1;43190 -1;43266 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11238 B13056.71;26159 B13056.136;28029 B13056.80;29240 B13056.108;30138 B13056.81;33215 B13056.122;33728 B13056.82;34066 B13056.109;34512 B13056.83;29930 B13056.130;35755 B13056.84;37565 B13056.137;37744 B13056.85;40400 B13056.123;40497 B13056.86;40648 B13056.155;40748 B13056.87;33566 B13056.134;41183 B13056.96;41573 B13056.149;41717 B13056.97;42125 B13056.151;42262 B13056.98;42484 B13056.150;42649 B13056.99;36399 B13056.132;42373 B13056.100;42950 B13056.118;43015 B13056.101;43074 B13056.140;43125 B13056.102;43190 B13056.119;43266 B13056.103"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11236 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (1577695) 33554432, degreeTerms% "11236 1;11237 -1;30495 -1;35076 -1;35256 -1;35524 -1;35704 -1;36205 -1;36256 -1;36500 -1;33533 -1;41162 -1;41572 -1;41716 -1;42094 -1;42261 -1;42483 -1;42648 -1;33566 -1;41183 -1;41573 -1;41717 -1;42125 -1;42262 -1;42484 -1;42649 -1;36399 -1;42373 -1;42950 -1;43015 -1;43074 -1;43125 -1;43190 -1;43266 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11237 B13056.71;30495 B13056.133;35076 B13056.88;35256 B13056.112;35524 B13056.89;35704 B13056.124;36205 B13056.90;36256 B13056.139;36500 B13056.91;33533 B13056.131;41162 B13056.92;41572 B13056.156;41716 B13056.93;42094 B13056.144;42261 B13056.94;42483 B13056.157;42648 B13056.95;33566 B13056.134;41183 B13056.96;41573 B13056.149;41717 B13056.97;42125 B13056.151;42262 B13056.98;42484 B13056.150;42649 B13056.99;36399 B13056.132;42373 B13056.100;42950 B13056.118;43015 B13056.101;43074 B13056.140;43125 B13056.102;43190 B13056.119;43266 B13056.103"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11243 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (31493) 67108864, degreeTerms% "11243 1;11249 -1;19291 -1;20718 -1;21216 -1;21441 -1;28016 -1;30139 -1;33730 -1;34514 -1;28030 -1;30144 -1;33737 -1;34518 -1;35751 -1;37749 -1;40500 -1;40756 -1;35083 -1;35531 -1;36203 -1;36511 -1;41156 -1;41725 -1;42268 -1;42662 -1;41184 -1;41727 -1;42272 -1;42664 -1;42367 -1;43016 -1;43126 -1;43267 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11249 B13056.71;19291 B13056.72;20718 B13056.73;21216 B13056.74;21441 B13056.75;28016 B13056.76;30139 B13056.77;33730 B13056.78;34514 B13056.79;28030 B13056.80;30144 B13056.81;33737 B13056.82;34518 B13056.83;35751 B13056.84;37749 B13056.85;40500 B13056.86;40756 B13056.87;35083 B13056.88;35531 B13056.89;36203 B13056.90;36511 B13056.91;41156 B13056.92;41725 B13056.93;42268 B13056.94;42662 B13056.95;41184 B13056.135;41727 B13056.97;42272 B13056.98;42664 B13056.99;42367 B13056.100;43016 B13056.101;43126 B13056.102;43267 B13056.103"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13232
end
