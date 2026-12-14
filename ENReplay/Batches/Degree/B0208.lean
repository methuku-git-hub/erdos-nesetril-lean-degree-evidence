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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows13248
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015
public import ENReplay.Keys.P021
public import ENReplay.Keys.P034
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037
public import ENReplay.Keys.P045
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
public import ENReplay.Keys.P062
public import ENReplay.Keys.P064
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import ENReplay.Keys.P069
public import ENReplay.Keys.P070

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows13312

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11307 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-362013) 16777216, degreeTerms% "11307 1;11308 -1;34873 -1;35099 -1;35327 -1;35545 -1;35914 -1;36220 -1;36321 -1;36529 -1;39276 -1;41464 -1;41596 -1;41756 -1;42146 -1;42285 -1;42512 -1;42695 -1;39332 -1;41472 -1;41597 -1;41757 -1;42148 -1;42287 -1;42513 -1;42696 -1;42344 -1;42876 -1;42964 -1;43030 -1;43139 -1;43215 -1;43281 -1;43334 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11308 B13248.66;34873 B13248.128;35099 B13248.83;35327 B13248.107;35545 B13248.84;35914 B13248.119;36220 B13248.142;36321 B13248.108;36529 B13248.86;39276 B13248.126;41464 B13248.144;41596 B13248.109;41756 B13248.88;42146 B13248.120;42285 B13248.89;42512 B13248.110;42695 B13248.90;39332 B13248.129;41472 B13248.131;41597 B13248.111;41757 B13248.92;42148 B13248.121;42287 B13248.93;42513 B13248.112;42696 B13248.94;42344 B13248.127;42876 B13248.133;42964 B13248.113;43030 B13248.96;43139 B13248.122;43215 B13248.97;43281 B13248.114;43334 B13248.98"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11314 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-490715) 33554432, degreeTerms% "11314 1;11319 -1;19303 -1;20729 -1;21232 -1;21452 -1;28046 -2;30173 -2;33757 -2;34535 -2;35842 -1;37783 -1;40515 -1;40781 -1;35097 -1;35544 -1;36218 -1;36528 -1;41471 -2;41758 -2;42286 -2;42697 -2;42883 -1;43031 -1;43216 -1;43335 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11319 B13248.66;19303 B13248.67;20729 B13248.68;21232 B13248.141;21452 B13248.70;28046 B13248.71;30173 B13248.72;33757 B13248.73;34535 B13248.74;28046 B13248.75;30173 B13248.76;33757 B13248.77;34535 B13248.78;35842 B13248.79;37783 B13248.80;40515 B13248.81;40781 B13248.82;35097 B13248.83;35544 B13248.84;36218 B13248.142;36528 B13248.86;41471 B13248.130;41758 B13248.88;42286 B13248.89;42697 B13248.90;41471 B13248.131;41758 B13248.92;42286 B13248.93;42697 B13248.94;42883 B13248.133;43031 B13248.96;43216 B13248.97;43335 B13248.98"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11314 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-142817) 8388608, degreeTerms% "11314 1;11318 -1;19791 -1;20729 -1;21335 -1;21452 -1;29328 -2;30173 -2;34162 -2;34535 -2;37589 -1;37783 -1;40664 -1;40781 -1;35326 -1;35544 -1;36320 -1;36528 -1;41598 -2;41758 -2;42514 -2;42697 -2;42965 -1;43031 -1;43282 -1;43335 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11318 B13248.66;19791 B13248.99;20729 B13248.68;21335 B13248.100;21452 B13248.70;29328 B13248.101;30173 B13248.72;34162 B13248.102;34535 B13248.74;29328 B13248.103;30173 B13248.76;34162 B13248.104;34535 B13248.78;37589 B13248.105;37783 B13248.80;40664 B13248.106;40781 B13248.82;35326 B13248.107;35544 B13248.84;36320 B13248.108;36528 B13248.86;41598 B13248.109;41758 B13248.88;42514 B13248.110;42697 B13248.90;41598 B13248.111;41758 B13248.92;42514 B13248.112;42697 B13248.94;42965 B13248.113;43031 B13248.96;43282 B13248.114;43335 B13248.98"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11314 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1147779) 67108864, degreeTerms% "11314 1;11317 -1;20958 -1;21232 -1;21335 -1;21452 -1;33242 -2;33757 -2;34162 -2;34535 -2;40422 -1;40515 -1;40664 -1;40781 -1;35913 -1;36218 -1;36320 -1;36528 -1;42147 -2;42286 -2;42514 -2;42697 -2;43140 -1;43216 -1;43282 -1;43335 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11317 B13248.66;20958 B13248.115;21232 B13248.141;21335 B13248.100;21452 B13248.70;33242 B13248.116;33757 B13248.73;34162 B13248.102;34535 B13248.74;33242 B13248.117;33757 B13248.77;34162 B13248.104;34535 B13248.78;40422 B13248.118;40515 B13248.81;40664 B13248.106;40781 B13248.82;35913 B13248.119;36218 B13248.142;36320 B13248.108;36528 B13248.86;42147 B13248.120;42286 B13248.89;42514 B13248.110;42697 B13248.90;42147 B13248.121;42286 B13248.93;42514 B13248.112;42697 B13248.94;43140 B13248.122;43216 B13248.97;43282 B13248.114;43335 B13248.98"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11314 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-173201) 33554432, degreeTerms% "11314 1;11316 -1;26704 -1;28046 -1;29328 -1;30173 -1;33242 -1;33757 -1;34162 -1;34535 -1;33872 -1;35842 -1;37589 -1;37783 -1;40422 -1;40515 -1;40664 -1;40781 -1;39314 -1;41471 -1;41598 -1;41758 -1;42147 -1;42286 -1;42514 -1;42697 -1;42376 -1;42883 -1;42965 -1;43031 -1;43140 -1;43216 -1;43282 -1;43335 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11316 B13248.123;26704 B13248.124;28046 B13248.71;29328 B13248.101;30173 B13248.72;33242 B13248.116;33757 B13248.73;34162 B13248.102;34535 B13248.74;33872 B13248.125;35842 B13248.79;37589 B13248.105;37783 B13248.80;40422 B13248.118;40515 B13248.81;40664 B13248.106;40781 B13248.82;39314 B13248.126;41471 B13248.130;41598 B13248.109;41758 B13248.88;42147 B13248.120;42286 B13248.89;42514 B13248.110;42697 B13248.90;42376 B13248.127;42883 B13248.133;42965 B13248.113;43031 B13248.96;43140 B13248.122;43216 B13248.97;43282 B13248.114;43335 B13248.98"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-173201) 33554432, degreeTerms% "11314 1;11316 -1;26704 -1;28046 -1;29328 -1;30173 -1;33242 -1;33757 -1;34162 -1;34535 -1;33872 -1;35842 -1;37589 -1;37783 -1;40422 -1;40515 -1;40664 -1;40781 -1;39314 -1;41471 -1;41598 -1;41758 -1;42147 -1;42286 -1;42514 -1;42697 -1;42376 -1;42883 -1;42965 -1;43031 -1;43140 -1;43216 -1;43282 -1;43335 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11314 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-415871) 33554432, degreeTerms% "11314 1;11315 -1;34872 -1;35097 -1;35326 -1;35544 -1;35913 -1;36218 -1;36320 -1;36528 -1;39314 -2;41471 -2;41598 -2;41758 -2;42147 -2;42286 -2;42514 -2;42697 -2;42376 -1;42883 -1;42965 -1;43031 -1;43140 -1;43216 -1;43282 -1;43335 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11315 B13248.66;34872 B13248.128;35097 B13248.83;35326 B13248.107;35544 B13248.84;35913 B13248.119;36218 B13248.142;36320 B13248.108;36528 B13248.86;39314 B13248.126;41471 B13248.130;41598 B13248.109;41758 B13248.88;42147 B13248.120;42286 B13248.89;42514 B13248.110;42697 B13248.90;39314 B13248.129;41471 B13248.131;41598 B13248.111;41758 B13248.92;42147 B13248.121;42286 B13248.93;42514 B13248.112;42697 B13248.94;42376 B13248.127;42883 B13248.133;42965 B13248.113;43031 B13248.96;43140 B13248.122;43216 B13248.97;43282 B13248.114;43335 B13248.98"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11320 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (897653) 67108864, degreeTerms% "11320 1;11326 -1;19305 -1;20730 -1;21236 -1;21453 -1;28047 -1;30174 -1;33758 -1;34536 -1;28048 -1;30175 -1;33759 -1;34537 -1;35848 -1;37784 -1;40516 -1;40783 -1;35101 -1;35547 -1;36224 -1;36532 -1;41473 -1;41760 -1;42288 -1;42699 -1;41475 -1;41761 -1;42290 -1;42700 -1;42884 -1;43033 -1;43220 -1;43339 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11326 B13248.66;19305 B13248.67;20730 B13248.68;21236 B13248.141;21453 B13248.70;28047 B13248.71;30174 B13248.72;33758 B13248.73;34536 B13248.74;28048 B13248.75;30175 B13248.76;33759 B13248.77;34537 B13248.78;35848 B13248.79;37784 B13248.80;40516 B13248.81;40783 B13248.82;35101 B13248.83;35547 B13248.84;36224 B13248.142;36532 B13248.86;41473 B13248.130;41760 B13248.88;42288 B13248.89;42699 B13248.90;41475 B13248.131;41761 B13248.92;42290 B13248.93;42700 B13248.94;42884 B13248.95;43033 B13248.96;43220 B13248.97;43339 B13248.98"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11320 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-132491) 33554432, degreeTerms% "11320 1;11325 -1;19772 -1;20730 -1;21313 -1;21453 -1;29286 -1;30174 -1;34121 -1;34536 -1;29296 -1;30175 -1;34142 -1;34537 -1;37582 -1;37784 -1;40666 -1;40783 -1;35318 -1;35547 -1;36311 -1;36532 -1;41600 -1;41760 -1;42516 -1;42699 -1;41601 -1;41761 -1;42517 -1;42700 -1;42967 -1;43033 -1;43286 -1;43339 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11325 B13248.66;19772 B13248.99;20730 B13248.68;21313 B13248.100;21453 B13248.70;29286 B13248.101;30174 B13248.72;34121 B13248.102;34536 B13248.74;29296 B13248.103;30175 B13248.76;34142 B13248.104;34537 B13248.78;37582 B13248.135;37784 B13248.80;40666 B13248.106;40783 B13248.82;35318 B13248.107;35547 B13248.84;36311 B13248.108;36532 B13248.86;41600 B13248.109;41760 B13248.88;42516 B13248.110;42699 B13248.90;41601 B13248.111;41761 B13248.92;42517 B13248.112;42700 B13248.94;42967 B13248.113;43033 B13248.96;43286 B13248.114;43339 B13248.98"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11320 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1160789) 67108864, degreeTerms% "11320 1;11324 -1;20959 -1;21236 -1;21313 -1;21453 -1;33243 -1;33758 -1;34121 -1;34536 -1;33244 -1;33759 -1;34142 -1;34537 -1;40423 -1;40516 -1;40666 -1;40783 -1;35916 -1;36224 -1;36311 -1;36532 -1;42149 -1;42288 -1;42516 -1;42699 -1;42151 -1;42290 -1;42517 -1;42700 -1;43144 -1;43220 -1;43286 -1;43339 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11324 B13248.66;20959 B13248.115;21236 B13248.141;21313 B13248.100;21453 B13248.70;33243 B13248.116;33758 B13248.73;34121 B13248.102;34536 B13248.74;33244 B13248.117;33759 B13248.77;34142 B13248.104;34537 B13248.78;40423 B13248.118;40516 B13248.81;40666 B13248.106;40783 B13248.82;35916 B13248.119;36224 B13248.142;36311 B13248.108;36532 B13248.86;42149 B13248.120;42288 B13248.89;42516 B13248.110;42699 B13248.90;42151 B13248.121;42290 B13248.93;42517 B13248.112;42700 B13248.94;43144 B13248.122;43220 B13248.97;43286 B13248.114;43339 B13248.98"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11320 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (140727) 16777216, degreeTerms% "11320 1;11323 -1;26668 -1;28047 -1;29286 -1;30174 -1;33243 -1;33758 -1;34121 -1;34536 -1;33851 -1;35848 -1;37582 -1;37784 -1;40423 -1;40516 -1;40666 -1;40783 -1;39287 -1;41473 -1;41600 -1;41760 -1;42149 -1;42288 -1;42516 -1;42699 -1;42355 -1;42884 -1;42967 -1;43033 -1;43144 -1;43220 -1;43286 -1;43339 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11323 B13248.66;26668 B13248.124;28047 B13248.71;29286 B13248.101;30174 B13248.72;33243 B13248.116;33758 B13248.73;34121 B13248.102;34536 B13248.74;33851 B13248.125;35848 B13248.79;37582 B13248.135;37784 B13248.80;40423 B13248.118;40516 B13248.81;40666 B13248.106;40783 B13248.82;39287 B13248.126;41473 B13248.130;41600 B13248.109;41760 B13248.88;42149 B13248.120;42288 B13248.89;42516 B13248.110;42699 B13248.90;42355 B13248.127;42884 B13248.95;42967 B13248.113;43033 B13248.96;43144 B13248.122;43220 B13248.97;43286 B13248.114;43339 B13248.98"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11320 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (209583) 16777216, degreeTerms% "11320 1;11322 -1;26705 -1;28048 -1;29296 -1;30175 -1;33244 -1;33759 -1;34142 -1;34537 -1;33851 -1;35848 -1;37582 -1;37784 -1;40423 -1;40516 -1;40666 -1;40783 -1;39340 -1;41475 -1;41601 -1;41761 -1;42151 -1;42290 -1;42517 -1;42700 -1;42355 -1;42884 -1;42967 -1;43033 -1;43144 -1;43220 -1;43286 -1;43339 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11322 B13248.66;26705 B13248.134;28048 B13248.75;29296 B13248.103;30175 B13248.76;33244 B13248.117;33759 B13248.77;34142 B13248.104;34537 B13248.78;33851 B13248.125;35848 B13248.79;37582 B13248.135;37784 B13248.80;40423 B13248.118;40516 B13248.81;40666 B13248.106;40783 B13248.82;39340 B13248.129;41475 B13248.131;41601 B13248.111;41761 B13248.92;42151 B13248.121;42290 B13248.93;42517 B13248.112;42700 B13248.94;42355 B13248.127;42884 B13248.95;42967 B13248.113;43033 B13248.96;43144 B13248.122;43220 B13248.97;43286 B13248.114;43339 B13248.98"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11320 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (685125) 33554432, degreeTerms% "11320 1;11321 -1;34875 -1;35101 -1;35318 -1;35547 -1;35916 -1;36224 -1;36311 -1;36532 -1;39287 -1;41473 -1;41600 -1;41760 -1;42149 -1;42288 -1;42516 -1;42699 -1;39340 -1;41475 -1;41601 -1;41761 -1;42151 -1;42290 -1;42517 -1;42700 -1;42355 -1;42884 -1;42967 -1;43033 -1;43144 -1;43220 -1;43286 -1;43339 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11321 B13248.66;34875 B13248.128;35101 B13248.83;35318 B13248.107;35547 B13248.84;35916 B13248.119;36224 B13248.142;36311 B13248.108;36532 B13248.86;39287 B13248.126;41473 B13248.130;41600 B13248.109;41760 B13248.88;42149 B13248.120;42288 B13248.89;42516 B13248.110;42699 B13248.90;39340 B13248.129;41475 B13248.131;41601 B13248.111;41761 B13248.92;42151 B13248.121;42290 B13248.93;42517 B13248.112;42700 B13248.94;42355 B13248.127;42884 B13248.95;42967 B13248.113;43033 B13248.96;43144 B13248.122;43220 B13248.97;43286 B13248.114;43339 B13248.98"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11327 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-651639) 67108864, degreeTerms% "11327 1;11332 -1;19306 -1;20731 -1;21237 -1;21454 -1;28049 -2;30177 -2;33760 -2;34538 -2;35851 -1;37786 -1;40517 -1;40784 -1;35100 -1;35546 -1;36223 -1;36531 -1;41474 -2;41762 -2;42289 -2;42701 -2;42885 -1;43034 -1;43221 -1;43340 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11332 B13248.66;19306 B13248.67;20731 B13248.68;21237 B13248.141;21454 B13248.70;28049 B13248.71;30177 B13248.72;33760 B13248.73;34538 B13248.74;28049 B13248.75;30177 B13248.76;33760 B13248.77;34538 B13248.78;35851 B13248.79;37786 B13248.80;40517 B13248.81;40784 B13248.82;35100 B13248.83;35546 B13248.84;36223 B13248.142;36531 B13248.86;41474 B13248.130;41762 B13248.88;42289 B13248.89;42701 B13248.90;41474 B13248.131;41762 B13248.92;42289 B13248.93;42701 B13248.94;42885 B13248.95;43034 B13248.96;43221 B13248.97;43340 B13248.98"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11327 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (10725) 16777216, degreeTerms% "11327 1;11331 -1;19780 -1;20731 -1;21328 -1;21454 -1;29313 -2;30177 -2;34151 -2;34538 -2;37591 -1;37786 -1;40667 -1;40784 -1;35304 -1;35546 -1;36303 -1;36531 -1;41602 -2;41762 -2;42518 -2;42701 -2;42968 -1;43034 -1;43287 -1;43340 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11331 B13248.66;19780 B13248.99;20731 B13248.68;21328 B13248.100;21454 B13248.70;29313 B13248.101;30177 B13248.72;34151 B13248.102;34538 B13248.74;29313 B13248.103;30177 B13248.76;34151 B13248.104;34538 B13248.78;37591 B13248.105;37786 B13248.80;40667 B13248.106;40784 B13248.82;35304 B13248.107;35546 B13248.84;36303 B13248.108;36531 B13248.86;41602 B13248.109;41762 B13248.88;42518 B13248.110;42701 B13248.90;41602 B13248.111;41762 B13248.92;42518 B13248.112;42701 B13248.94;42968 B13248.113;43034 B13248.96;43287 B13248.114;43340 B13248.98"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11327 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-744695) 67108864, degreeTerms% "11327 1;11330 -1;20960 -1;21237 -1;21328 -1;21454 -1;33245 -2;33760 -2;34151 -2;34538 -2;40424 -1;40517 -1;40667 -1;40784 -1;35915 -1;36223 -1;36303 -1;36531 -1;42150 -2;42289 -2;42518 -2;42701 -2;43145 -1;43221 -1;43287 -1;43340 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11330 B13248.66;20960 B13248.115;21237 B13248.141;21328 B13248.100;21454 B13248.70;33245 B13248.116;33760 B13248.73;34151 B13248.102;34538 B13248.74;33245 B13248.117;33760 B13248.77;34151 B13248.104;34538 B13248.78;40424 B13248.118;40517 B13248.81;40667 B13248.106;40784 B13248.82;35915 B13248.119;36223 B13248.142;36303 B13248.108;36531 B13248.86;42150 B13248.120;42289 B13248.89;42518 B13248.110;42701 B13248.90;42150 B13248.121;42289 B13248.93;42518 B13248.112;42701 B13248.94;43145 B13248.122;43221 B13248.97;43287 B13248.114;43340 B13248.98"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13312
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13328

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11327 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-379835) 33554432, degreeTerms% "11327 1;11329 -1;26706 -1;28049 -1;29313 -1;30177 -1;33245 -1;33760 -1;34151 -1;34538 -1;33875 -1;35851 -1;37591 -1;37786 -1;40424 -1;40517 -1;40667 -1;40784 -1;39321 -1;41474 -1;41602 -1;41762 -1;42150 -1;42289 -1;42518 -1;42701 -1;42384 -1;42885 -1;42968 -1;43034 -1;43145 -1;43221 -1;43287 -1;43340 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11329 B13248.123;26706 B13248.124;28049 B13248.71;29313 B13248.101;30177 B13248.72;33245 B13248.116;33760 B13248.73;34151 B13248.102;34538 B13248.74;33875 B13248.125;35851 B13248.79;37591 B13248.105;37786 B13248.80;40424 B13248.118;40517 B13248.81;40667 B13248.106;40784 B13248.82;39321 B13248.126;41474 B13248.130;41602 B13248.109;41762 B13248.88;42150 B13248.120;42289 B13248.89;42518 B13248.110;42701 B13248.90;42384 B13248.127;42885 B13248.95;42968 B13248.113;43034 B13248.96;43145 B13248.122;43221 B13248.97;43287 B13248.114;43340 B13248.98"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-379835) 33554432, degreeTerms% "11327 1;11329 -1;26706 -1;28049 -1;29313 -1;30177 -1;33245 -1;33760 -1;34151 -1;34538 -1;33875 -1;35851 -1;37591 -1;37786 -1;40424 -1;40517 -1;40667 -1;40784 -1;39321 -1;41474 -1;41602 -1;41762 -1;42150 -1;42289 -1;42518 -1;42701 -1;42384 -1;42885 -1;42968 -1;43034 -1;43145 -1;43221 -1;43287 -1;43340 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11327 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-94813) 16777216, degreeTerms% "11327 1;11328 -1;34874 -1;35100 -1;35304 -1;35546 -1;35915 -1;36223 -1;36303 -1;36531 -1;39321 -2;41474 -2;41602 -2;41762 -2;42150 -2;42289 -2;42518 -2;42701 -2;42384 -1;42885 -1;42968 -1;43034 -1;43145 -1;43221 -1;43287 -1;43340 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11328 B13248.66;34874 B13248.128;35100 B13248.83;35304 B13248.107;35546 B13248.84;35915 B13248.119;36223 B13248.142;36303 B13248.108;36531 B13248.86;39321 B13248.126;41474 B13248.130;41602 B13248.109;41762 B13248.88;42150 B13248.120;42289 B13248.89;42518 B13248.110;42701 B13248.90;39321 B13248.129;41474 B13248.131;41602 B13248.111;41762 B13248.92;42150 B13248.121;42289 B13248.93;42518 B13248.112;42701 B13248.94;42384 B13248.127;42885 B13248.95;42968 B13248.113;43034 B13248.96;43145 B13248.122;43221 B13248.97;43287 B13248.114;43340 B13248.98"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11333 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-896061) 67108864, degreeTerms% "11333 1;11339 -1;19307 -1;20732 -1;21234 -1;21455 -1;28050 -1;30178 -1;33761 -1;34539 -1;28052 -1;30180 -1;33763 -1;34540 -1;35849 -1;37788 -1;40519 -1;40787 -1;35102 -1;35548 -1;36222 -1;36534 -1;41476 -1;41765 -1;42292 -1;42705 -1;41477 -1;41766 -1;42293 -1;42706 -1;42886 -1;43035 -1;43222 -1;43341 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11339 B13248.66;19307 B13248.67;20732 B13248.68;21234 B13248.141;21455 B13248.70;28050 B13248.71;30178 B13248.72;33761 B13248.73;34539 B13248.74;28052 B13248.75;30180 B13248.76;33763 B13248.77;34540 B13248.78;35849 B13248.79;37788 B13248.80;40519 B13248.81;40787 B13248.82;35102 B13248.83;35548 B13248.84;36222 B13248.142;36534 B13248.86;41476 B13248.130;41765 B13248.88;42292 B13248.89;42705 B13248.90;41477 B13248.131;41766 B13248.92;42293 B13248.93;42706 B13248.94;42886 B13248.95;43035 B13248.96;43222 B13248.97;43341 B13248.98"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11333 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (166823) 67108864, degreeTerms% "11333 1;11338 -1;19792 -1;20732 -1;21336 -1;21455 -1;29329 -1;30178 -1;34163 -1;34539 -1;29331 -1;30180 -1;34165 -1;34540 -1;37593 -1;37788 -1;40670 -1;40787 -1;35328 -1;35548 -1;36323 -1;36534 -1;41605 -1;41765 -1;42522 -1;42705 -1;41606 -1;41766 -1;42523 -1;42706 -1;42971 -1;43035 -1;43288 -1;43341 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11338 B13248.66;19792 B13248.99;20732 B13248.68;21336 B13248.100;21455 B13248.70;29329 B13248.101;30178 B13248.72;34163 B13248.102;34539 B13248.74;29331 B13248.103;30180 B13248.76;34165 B13248.104;34540 B13248.78;37593 B13248.105;37788 B13248.80;40670 B13248.106;40787 B13248.82;35328 B13248.107;35548 B13248.84;36323 B13248.108;36534 B13248.86;41605 B13248.109;41765 B13248.88;42522 B13248.110;42705 B13248.90;41606 B13248.111;41766 B13248.92;42523 B13248.112;42706 B13248.94;42971 B13248.113;43035 B13248.96;43288 B13248.114;43341 B13248.98"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11333 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (5205) 67108864, degreeTerms% "11333 1;11337 -1;20954 -1;21234 -1;21336 -1;21455 -1;33246 -1;33761 -1;34163 -1;34539 -1;33248 -1;33763 -1;34165 -1;34540 -1;40426 -1;40519 -1;40670 -1;40787 -1;35911 -1;36222 -1;36323 -1;36534 -1;42153 -1;42292 -1;42522 -1;42705 -1;42154 -1;42293 -1;42523 -1;42706 -1;43146 -1;43222 -1;43288 -1;43341 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11337 B13248.66;20954 B13248.115;21234 B13248.141;21336 B13248.100;21455 B13248.70;33246 B13248.116;33761 B13248.73;34163 B13248.102;34539 B13248.74;33248 B13248.117;33763 B13248.77;34165 B13248.104;34540 B13248.78;40426 B13248.118;40519 B13248.81;40670 B13248.106;40787 B13248.82;35911 B13248.119;36222 B13248.142;36323 B13248.108;36534 B13248.86;42153 B13248.120;42292 B13248.89;42522 B13248.110;42705 B13248.90;42154 B13248.121;42293 B13248.93;42523 B13248.112;42706 B13248.94;43146 B13248.122;43222 B13248.97;43288 B13248.114;43341 B13248.98"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11333 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (154053) 67108864, degreeTerms% "11333 1;11336 -1;26677 -1;28050 -1;29329 -1;30178 -1;33246 -1;33761 -1;34163 -1;34539 -1;33859 -1;35849 -1;37593 -1;37788 -1;40426 -1;40519 -1;40670 -1;40787 -1;39297 -1;41476 -1;41605 -1;41765 -1;42153 -1;42292 -1;42522 -1;42705 -1;42371 -1;42886 -1;42971 -1;43035 -1;43146 -1;43222 -1;43288 -1;43341 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11336 B13248.66;26677 B13248.124;28050 B13248.71;29329 B13248.101;30178 B13248.72;33246 B13248.116;33761 B13248.73;34163 B13248.102;34539 B13248.74;33859 B13248.125;35849 B13248.79;37593 B13248.105;37788 B13248.80;40426 B13248.118;40519 B13248.81;40670 B13248.106;40787 B13248.82;39297 B13248.126;41476 B13248.130;41605 B13248.109;41765 B13248.88;42153 B13248.120;42292 B13248.89;42522 B13248.110;42705 B13248.90;42371 B13248.127;42886 B13248.95;42971 B13248.113;43035 B13248.96;43146 B13248.122;43222 B13248.97;43288 B13248.114;43341 B13248.98"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11333 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-642129) 67108864, degreeTerms% "11333 1;11335 -1;26707 -1;28052 -1;29331 -1;30180 -1;33248 -1;33763 -1;34165 -1;34540 -1;33859 -1;35849 -1;37593 -1;37788 -1;40426 -1;40519 -1;40670 -1;40787 -1;39341 -1;41477 -1;41606 -1;41766 -1;42154 -1;42293 -1;42523 -1;42706 -1;42371 -1;42886 -1;42971 -1;43035 -1;43146 -1;43222 -1;43288 -1;43341 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11335 B13248.66;26707 B13248.134;28052 B13248.75;29331 B13248.103;30180 B13248.76;33248 B13248.117;33763 B13248.77;34165 B13248.104;34540 B13248.78;33859 B13248.125;35849 B13248.79;37593 B13248.105;37788 B13248.80;40426 B13248.118;40519 B13248.81;40670 B13248.106;40787 B13248.82;39341 B13248.129;41477 B13248.131;41606 B13248.111;41766 B13248.92;42154 B13248.121;42293 B13248.93;42523 B13248.112;42706 B13248.94;42371 B13248.127;42886 B13248.95;42971 B13248.113;43035 B13248.96;43146 B13248.122;43222 B13248.97;43288 B13248.114;43341 B13248.98"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11333 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-7887) 8388608, degreeTerms% "11333 1;11334 -1;34876 -1;35102 -1;35328 -1;35548 -1;35911 -1;36222 -1;36323 -1;36534 -1;39297 -1;41476 -1;41605 -1;41765 -1;42153 -1;42292 -1;42522 -1;42705 -1;39341 -1;41477 -1;41606 -1;41766 -1;42154 -1;42293 -1;42523 -1;42706 -1;42371 -1;42886 -1;42971 -1;43035 -1;43146 -1;43222 -1;43288 -1;43341 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11334 B13248.66;34876 B13248.128;35102 B13248.83;35328 B13248.107;35548 B13248.84;35911 B13248.119;36222 B13248.142;36323 B13248.108;36534 B13248.86;39297 B13248.126;41476 B13248.130;41605 B13248.109;41765 B13248.88;42153 B13248.120;42292 B13248.89;42522 B13248.110;42705 B13248.90;39341 B13248.129;41477 B13248.131;41606 B13248.111;41766 B13248.92;42154 B13248.121;42293 B13248.93;42523 B13248.112;42706 B13248.94;42371 B13248.127;42886 B13248.95;42971 B13248.113;43035 B13248.96;43146 B13248.122;43222 B13248.97;43288 B13248.114;43341 B13248.98"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11340 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-29763) 1048576, degreeTerms% "11340 1;11346 -1;19308 -1;20733 -1;21238 -1;21456 -1;28031 -1;30158 -1;33765 -1;34542 -1;28043 -1;30181 -1;33786 -1;34554 -1;35825 -1;37761 -1;40521 -1;40788 -1;35117 -1;35558 -1;36234 -1;36553 -1;41461 -1;41767 -1;42296 -1;42707 -1;41469 -1;41778 -1;42303 -1;42719 -1;42872 -1;43036 -1;43223 -1;43342 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11346 B13248.66;19308 B13248.67;20733 B13248.68;21238 B13248.69;21456 B13248.70;28031 B13248.143;30158 B13248.72;33765 B13248.73;34542 B13248.74;28043 B13248.145;30181 B13248.76;33786 B13248.77;34554 B13248.78;35825 B13248.79;37761 B13248.80;40521 B13248.81;40788 B13248.82;35117 B13248.83;35558 B13248.84;36234 B13248.85;36553 B13248.86;41461 B13248.146;41767 B13248.88;42296 B13248.89;42707 B13248.90;41469 B13248.147;41778 B13248.92;42303 B13248.132;42719 B13248.94;42872 B13248.133;43036 B13248.96;43223 B13248.97;43342 B13248.98"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11340 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-138303) 8388608, degreeTerms% "11340 1;11345 -1;19793 -1;20733 -1;21338 -1;21456 -1;29319 -1;30158 -1;34167 -1;34542 -1;29332 -1;30181 -1;34174 -1;34554 -1;37576 -1;37761 -1;40671 -1;40788 -1;35334 -1;35558 -1;36330 -1;36553 -1;41607 -1;41767 -1;42524 -1;42707 -1;41617 -1;41778 -1;42535 -1;42719 -1;42972 -1;43036 -1;43289 -1;43342 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11345 B13248.66;19793 B13248.99;20733 B13248.68;21338 B13248.100;21456 B13248.70;29319 B13248.101;30158 B13248.72;34167 B13248.102;34542 B13248.74;29332 B13248.103;30181 B13248.76;34174 B13248.104;34554 B13248.78;37576 B13248.105;37761 B13248.80;40671 B13248.106;40788 B13248.82;35334 B13248.107;35558 B13248.84;36330 B13248.108;36553 B13248.86;41607 B13248.109;41767 B13248.88;42524 B13248.110;42707 B13248.90;41617 B13248.111;41778 B13248.92;42535 B13248.112;42719 B13248.94;42972 B13248.113;43036 B13248.96;43289 B13248.114;43342 B13248.98"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11340 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-433) 16384, degreeTerms% "11340 1;11344 -1;20982 -1;21238 -1;21338 -1;21456 -1;33250 -1;33765 -1;34167 -1;34542 -1;33260 -1;33786 -1;34174 -1;34554 -1;40428 -1;40521 -1;40671 -1;40788 -1;35947 -1;36234 -1;36330 -1;36553 -1;42157 -1;42296 -1;42524 -1;42707 -1;42178 -1;42303 -1;42535 -1;42719 -1;43147 -1;43223 -1;43289 -1;43342 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11344 B13248.66;20982 B13248.115;21238 B13248.69;21338 B13248.100;21456 B13248.70;33250 B13248.116;33765 B13248.73;34167 B13248.102;34542 B13248.74;33260 B13248.117;33786 B13248.77;34174 B13248.104;34554 B13248.78;40428 B13248.118;40521 B13248.81;40671 B13248.106;40788 B13248.82;35947 B13248.119;36234 B13248.85;36330 B13248.108;36553 B13248.86;42157 B13248.120;42296 B13248.89;42524 B13248.110;42707 B13248.90;42178 B13248.121;42303 B13248.132;42535 B13248.112;42719 B13248.94;43147 B13248.122;43223 B13248.97;43289 B13248.114;43342 B13248.98"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11340 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-864109) 33554432, degreeTerms% "11340 1;11343 -1;26652 -1;28031 -1;29319 -1;30158 -1;33250 -1;33765 -1;34167 -1;34542 -1;33831 -1;35825 -1;37576 -1;37761 -1;40428 -1;40521 -1;40671 -1;40788 -1;39267 -1;41461 -1;41607 -1;41767 -1;42157 -1;42296 -1;42524 -1;42707 -1;42334 -1;42872 -1;42972 -1;43036 -1;43147 -1;43223 -1;43289 -1;43342 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11343 B13248.66;26652 B13248.124;28031 B13248.143;29319 B13248.101;30158 B13248.72;33250 B13248.116;33765 B13248.73;34167 B13248.102;34542 B13248.74;33831 B13248.125;35825 B13248.79;37576 B13248.105;37761 B13248.80;40428 B13248.118;40521 B13248.81;40671 B13248.106;40788 B13248.82;39267 B13248.126;41461 B13248.146;41607 B13248.109;41767 B13248.88;42157 B13248.120;42296 B13248.89;42524 B13248.110;42707 B13248.90;42334 B13248.127;42872 B13248.133;42972 B13248.113;43036 B13248.96;43147 B13248.122;43223 B13248.97;43289 B13248.114;43342 B13248.98"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11340 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1657807) 67108864, degreeTerms% "11340 1;11342 -1;26697 -1;28043 -1;29332 -1;30181 -1;33260 -1;33786 -1;34174 -1;34554 -1;33831 -1;35825 -1;37576 -1;37761 -1;40428 -1;40521 -1;40671 -1;40788 -1;39330 -1;41469 -1;41617 -1;41778 -1;42178 -1;42303 -1;42535 -1;42719 -1;42334 -1;42872 -1;42972 -1;43036 -1;43147 -1;43223 -1;43289 -1;43342 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11342 B13248.66;26697 B13248.134;28043 B13248.145;29332 B13248.103;30181 B13248.76;33260 B13248.117;33786 B13248.77;34174 B13248.104;34554 B13248.78;33831 B13248.125;35825 B13248.79;37576 B13248.105;37761 B13248.80;40428 B13248.118;40521 B13248.81;40671 B13248.106;40788 B13248.82;39330 B13248.129;41469 B13248.147;41617 B13248.111;41778 B13248.92;42178 B13248.121;42303 B13248.132;42535 B13248.112;42719 B13248.94;42334 B13248.127;42872 B13248.133;42972 B13248.113;43036 B13248.96;43147 B13248.122;43223 B13248.97;43289 B13248.114;43342 B13248.98"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11340 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1200571) 67108864, degreeTerms% "11340 1;11341 -1;34884 -1;35117 -1;35334 -1;35558 -1;35947 -1;36234 -1;36330 -1;36553 -1;39267 -1;41461 -1;41607 -1;41767 -1;42157 -1;42296 -1;42524 -1;42707 -1;39330 -1;41469 -1;41617 -1;41778 -1;42178 -1;42303 -1;42535 -1;42719 -1;42334 -1;42872 -1;42972 -1;43036 -1;43147 -1;43223 -1;43289 -1;43342 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11341 B13248.66;34884 B13248.128;35117 B13248.83;35334 B13248.107;35558 B13248.84;35947 B13248.119;36234 B13248.85;36330 B13248.108;36553 B13248.86;39267 B13248.126;41461 B13248.146;41607 B13248.109;41767 B13248.88;42157 B13248.120;42296 B13248.89;42524 B13248.110;42707 B13248.90;39330 B13248.129;41469 B13248.147;41617 B13248.111;41778 B13248.92;42178 B13248.121;42303 B13248.132;42535 B13248.112;42719 B13248.94;42334 B13248.127;42872 B13248.133;42972 B13248.113;43036 B13248.96;43147 B13248.122;43223 B13248.97;43289 B13248.114;43342 B13248.98"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11347 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-815781) 33554432, degreeTerms% "11347 1;11352 -1;19309 -1;20734 -1;21239 -1;21457 -1;28033 -2;30160 -2;33767 -2;34544 -2;35826 -1;37762 -1;40522 -1;40789 -1;35118 -1;35559 -1;36235 -1;36554 -1;41462 -2;41768 -2;42297 -2;42708 -2;42873 -1;43037 -1;43224 -1;43343 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11352 B13248.66;19309 B13248.67;20734 B13248.68;21239 B13248.69;21457 B13248.70;28033 B13248.143;30160 B13248.72;33767 B13248.73;34544 B13248.74;28033 B13248.145;30160 B13248.76;33767 B13248.77;34544 B13248.78;35826 B13248.79;37762 B13248.80;40522 B13248.81;40789 B13248.82;35118 B13248.83;35559 B13248.84;36235 B13248.85;36554 B13248.86;41462 B13248.146;41768 B13248.88;42297 B13248.148;42708 B13248.90;41462 B13248.147;41768 B13248.92;42297 B13248.132;42708 B13248.94;42873 B13248.133;43037 B13248.96;43224 B13248.97;43343 B13248.98"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13328
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13344

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11347 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-183273) 8388608, degreeTerms% "11347 1;11351 -1;19794 -1;20734 -1;21339 -1;21457 -1;29321 -2;30160 -2;34168 -2;34544 -2;37577 -1;37762 -1;40672 -1;40789 -1;35335 -1;35559 -1;36331 -1;36554 -1;41608 -2;41768 -2;42525 -2;42708 -2;42973 -1;43037 -1;43290 -1;43343 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11351 B13248.66;19794 B13248.99;20734 B13248.68;21339 B13248.100;21457 B13248.70;29321 B13248.101;30160 B13248.72;34168 B13248.102;34544 B13248.74;29321 B13248.103;30160 B13248.76;34168 B13248.104;34544 B13248.78;37577 B13248.105;37762 B13248.80;40672 B13248.106;40789 B13248.82;35335 B13248.107;35559 B13248.84;36331 B13248.108;36554 B13248.86;41608 B13248.109;41768 B13248.88;42525 B13248.110;42708 B13248.90;41608 B13248.111;41768 B13248.92;42525 B13248.112;42708 B13248.94;42973 B13248.113;43037 B13248.96;43290 B13248.114;43343 B13248.98"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11347 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-839639) 33554432, degreeTerms% "11347 1;11350 -1;20983 -1;21239 -1;21339 -1;21457 -1;33251 -2;33767 -2;34168 -2;34544 -2;40429 -1;40522 -1;40672 -1;40789 -1;35948 -1;36235 -1;36331 -1;36554 -1;42159 -2;42297 -2;42525 -2;42708 -2;43148 -1;43224 -1;43290 -1;43343 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11350 B13248.66;20983 B13248.115;21239 B13248.69;21339 B13248.100;21457 B13248.70;33251 B13248.116;33767 B13248.73;34168 B13248.102;34544 B13248.74;33251 B13248.117;33767 B13248.77;34168 B13248.104;34544 B13248.78;40429 B13248.118;40522 B13248.81;40672 B13248.106;40789 B13248.82;35948 B13248.119;36235 B13248.85;36331 B13248.108;36554 B13248.86;42159 B13248.120;42297 B13248.148;42525 B13248.110;42708 B13248.90;42159 B13248.121;42297 B13248.132;42525 B13248.112;42708 B13248.94;43148 B13248.122;43224 B13248.97;43290 B13248.114;43343 B13248.98"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11347 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1296539) 67108864, degreeTerms% "11347 1;11349 -1;26657 -1;28033 -1;29321 -1;30160 -1;33251 -1;33767 -1;34168 -1;34544 -1;33835 -1;35826 -1;37577 -1;37762 -1;40429 -1;40522 -1;40672 -1;40789 -1;39274 -1;41462 -1;41608 -1;41768 -1;42159 -1;42297 -1;42525 -1;42708 -1;42338 -1;42873 -1;42973 -1;43037 -1;43148 -1;43224 -1;43290 -1;43343 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11349 B13248.123;26657 B13248.124;28033 B13248.143;29321 B13248.101;30160 B13248.72;33251 B13248.116;33767 B13248.73;34168 B13248.102;34544 B13248.74;33835 B13248.125;35826 B13248.79;37577 B13248.105;37762 B13248.80;40429 B13248.118;40522 B13248.81;40672 B13248.106;40789 B13248.82;39274 B13248.126;41462 B13248.146;41608 B13248.109;41768 B13248.88;42159 B13248.120;42297 B13248.148;42525 B13248.110;42708 B13248.90;42338 B13248.127;42873 B13248.133;42973 B13248.113;43037 B13248.96;43148 B13248.122;43224 B13248.97;43290 B13248.114;43343 B13248.98"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1296539) 67108864, degreeTerms% "11347 1;11349 -1;26657 -1;28033 -1;29321 -1;30160 -1;33251 -1;33767 -1;34168 -1;34544 -1;33835 -1;35826 -1;37577 -1;37762 -1;40429 -1;40522 -1;40672 -1;40789 -1;39274 -1;41462 -1;41608 -1;41768 -1;42159 -1;42297 -1;42525 -1;42708 -1;42338 -1;42873 -1;42973 -1;43037 -1;43148 -1;43224 -1;43290 -1;43343 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11347 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-67885) 4194304, degreeTerms% "11347 1;11348 -1;34885 -1;35118 -1;35335 -1;35559 -1;35948 -1;36235 -1;36331 -1;36554 -1;39274 -2;41462 -2;41608 -2;41768 -2;42159 -2;42297 -2;42525 -2;42708 -2;42338 -1;42873 -1;42973 -1;43037 -1;43148 -1;43224 -1;43290 -1;43343 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11348 B13248.66;34885 B13248.128;35118 B13248.83;35335 B13248.107;35559 B13248.84;35948 B13248.119;36235 B13248.85;36331 B13248.108;36554 B13248.86;39274 B13248.126;41462 B13248.146;41608 B13248.109;41768 B13248.88;42159 B13248.120;42297 B13248.148;42525 B13248.110;42708 B13248.90;39274 B13248.129;41462 B13248.147;41608 B13248.111;41768 B13248.92;42159 B13248.121;42297 B13248.132;42525 B13248.112;42708 B13248.94;42338 B13248.127;42873 B13248.133;42973 B13248.113;43037 B13248.96;43148 B13248.122;43224 B13248.97;43290 B13248.114;43343 B13248.98"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11353 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1576899) 67108864, degreeTerms% "11353 1;11359 -1;19310 -1;20735 -1;21240 -1;21458 -1;28035 -1;30162 -1;33768 -1;34545 -1;28045 -1;30183 -1;33787 -1;34555 -1;35828 -1;37765 -1;40523 -1;40790 -1;35106 -1;35552 -1;36228 -1;36546 -1;41462 -1;41769 -1;42297 -1;42709 -1;41470 -1;41779 -1;42304 -1;42720 -1;42874 -1;43038 -1;43225 -1;43344 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11359 B13248.66;19310 B13248.67;20735 B13248.68;21240 B13248.141;21458 B13248.70;28035 B13248.143;30162 B13248.72;33768 B13248.73;34545 B13248.74;28045 B13248.145;30183 B13248.76;33787 B13248.77;34555 B13248.78;35828 B13248.79;37765 B13248.80;40523 B13248.81;40790 B13248.82;35106 B13248.83;35552 B13248.84;36228 B13248.142;36546 B13248.86;41462 B13248.144;41769 B13248.88;42297 B13248.89;42709 B13248.90;41470 B13248.147;41779 B13248.92;42304 B13248.93;42720 B13248.94;42874 B13248.133;43038 B13248.96;43225 B13248.97;43344 B13248.98"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11353 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1574029) 67108864, degreeTerms% "11353 1;11358 -1;19795 -1;20735 -1;21340 -1;21458 -1;29322 -1;30162 -1;34169 -1;34545 -1;29333 -1;30183 -1;34175 -1;34555 -1;37579 -1;37765 -1;40673 -1;40790 -1;35331 -1;35552 -1;36326 -1;36546 -1;41609 -1;41769 -1;42526 -1;42709 -1;41618 -1;41779 -1;42536 -1;42720 -1;42974 -1;43038 -1;43291 -1;43344 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11358 B13248.66;19795 B13248.99;20735 B13248.68;21340 B13248.100;21458 B13248.70;29322 B13248.101;30162 B13248.72;34169 B13248.102;34545 B13248.74;29333 B13248.103;30183 B13248.76;34175 B13248.104;34555 B13248.78;37579 B13248.105;37765 B13248.80;40673 B13248.106;40790 B13248.82;35331 B13248.107;35552 B13248.84;36326 B13248.108;36546 B13248.86;41609 B13248.109;41769 B13248.88;42526 B13248.110;42709 B13248.90;41618 B13248.111;41779 B13248.92;42536 B13248.112;42720 B13248.94;42974 B13248.113;43038 B13248.96;43291 B13248.114;43344 B13248.98"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11353 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-174883) 8388608, degreeTerms% "11353 1;11357 -1;20984 -1;21240 -1;21340 -1;21458 -1;33252 -1;33768 -1;34169 -1;34545 -1;33261 -1;33787 -1;34175 -1;34555 -1;40430 -1;40523 -1;40673 -1;40790 -1;35943 -1;36228 -1;36326 -1;36546 -1;42158 -1;42297 -1;42526 -1;42709 -1;42169 -1;42304 -1;42536 -1;42720 -1;43149 -1;43225 -1;43291 -1;43344 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11357 B13248.66;20984 B13248.115;21240 B13248.141;21340 B13248.100;21458 B13248.70;33252 B13248.116;33768 B13248.73;34169 B13248.102;34545 B13248.74;33261 B13248.117;33787 B13248.77;34175 B13248.104;34555 B13248.78;40430 B13248.118;40523 B13248.81;40673 B13248.106;40790 B13248.82;35943 B13248.119;36228 B13248.142;36326 B13248.108;36546 B13248.86;42158 B13248.120;42297 B13248.89;42526 B13248.110;42709 B13248.90;42169 B13248.121;42304 B13248.93;42536 B13248.112;42720 B13248.94;43149 B13248.122;43225 B13248.97;43291 B13248.114;43344 B13248.98"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11353 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-217413) 16777216, degreeTerms% "11353 1;11356 -1;26659 -1;28035 -1;29322 -1;30162 -1;33252 -1;33768 -1;34169 -1;34545 -1;33840 -1;35828 -1;37579 -1;37765 -1;40430 -1;40523 -1;40673 -1;40790 -1;39271 -1;41462 -1;41609 -1;41769 -1;42158 -1;42297 -1;42526 -1;42709 -1;42342 -1;42874 -1;42974 -1;43038 -1;43149 -1;43225 -1;43291 -1;43344 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11356 B13248.66;26659 B13248.124;28035 B13248.143;29322 B13248.101;30162 B13248.72;33252 B13248.116;33768 B13248.73;34169 B13248.102;34545 B13248.74;33840 B13248.125;35828 B13248.79;37579 B13248.105;37765 B13248.80;40430 B13248.118;40523 B13248.81;40673 B13248.106;40790 B13248.82;39271 B13248.126;41462 B13248.144;41609 B13248.109;41769 B13248.88;42158 B13248.120;42297 B13248.89;42526 B13248.110;42709 B13248.90;42342 B13248.127;42874 B13248.133;42974 B13248.113;43038 B13248.96;43149 B13248.122;43225 B13248.97;43291 B13248.114;43344 B13248.98"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11353 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-93335) 4194304, degreeTerms% "11353 1;11355 -1;26699 -1;28045 -1;29333 -1;30183 -1;33261 -1;33787 -1;34175 -1;34555 -1;33840 -1;35828 -1;37579 -1;37765 -1;40430 -1;40523 -1;40673 -1;40790 -1;39312 -1;41470 -1;41618 -1;41779 -1;42169 -1;42304 -1;42536 -1;42720 -1;42342 -1;42874 -1;42974 -1;43038 -1;43149 -1;43225 -1;43291 -1;43344 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11355 B13248.66;26699 B13248.134;28045 B13248.145;29333 B13248.103;30183 B13248.76;33261 B13248.117;33787 B13248.77;34175 B13248.104;34555 B13248.78;33840 B13248.125;35828 B13248.79;37579 B13248.105;37765 B13248.80;40430 B13248.118;40523 B13248.81;40673 B13248.106;40790 B13248.82;39312 B13248.129;41470 B13248.147;41618 B13248.111;41779 B13248.92;42169 B13248.121;42304 B13248.93;42536 B13248.112;42720 B13248.94;42342 B13248.127;42874 B13248.133;42974 B13248.113;43038 B13248.96;43149 B13248.122;43225 B13248.97;43291 B13248.114;43344 B13248.98"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11353 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-373691) 16777216, degreeTerms% "11353 1;11354 -1;34879 -1;35106 -1;35331 -1;35552 -1;35943 -1;36228 -1;36326 -1;36546 -1;39271 -1;41462 -1;41609 -1;41769 -1;42158 -1;42297 -1;42526 -1;42709 -1;39312 -1;41470 -1;41618 -1;41779 -1;42169 -1;42304 -1;42536 -1;42720 -1;42342 -1;42874 -1;42974 -1;43038 -1;43149 -1;43225 -1;43291 -1;43344 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11354 B13248.66;34879 B13248.128;35106 B13248.83;35331 B13248.107;35552 B13248.84;35943 B13248.119;36228 B13248.142;36326 B13248.108;36546 B13248.86;39271 B13248.126;41462 B13248.144;41609 B13248.109;41769 B13248.88;42158 B13248.120;42297 B13248.89;42526 B13248.110;42709 B13248.90;39312 B13248.129;41470 B13248.147;41618 B13248.111;41779 B13248.92;42169 B13248.121;42304 B13248.93;42536 B13248.112;42720 B13248.94;42342 B13248.127;42874 B13248.133;42974 B13248.113;43038 B13248.96;43149 B13248.122;43225 B13248.97;43291 B13248.114;43344 B13248.98"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11360 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-51639) 8388608, degreeTerms% "11360 1;11366 -1;19312 -1;20736 -1;21241 -1;21459 -1;28037 -1;30163 -1;33769 -1;34546 -1;28050 -1;30185 -1;33789 -1;34557 -1;35830 -1;37766 -1;40524 -1;40792 -1;35120 -1;35561 -1;36237 -1;36557 -1;41465 -1;41771 -1;42298 -1;42711 -1;41476 -1;41782 -1;42306 -1;42723 -1;42877 -1;43040 -1;43230 -1;43348 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11366 B13248.66;19312 B13248.67;20736 B13248.68;21241 B13248.69;21459 B13248.70;28037 B13248.143;30163 B13248.72;33769 B13248.73;34546 B13248.74;28050 B13248.145;30185 B13248.76;33789 B13248.77;34557 B13248.78;35830 B13248.79;37766 B13248.80;40524 B13248.81;40792 B13248.82;35120 B13248.83;35561 B13248.84;36237 B13248.85;36557 B13248.86;41465 B13248.146;41771 B13248.88;42298 B13248.89;42711 B13248.90;41476 B13248.147;41782 B13248.92;42306 B13248.132;42723 B13248.94;42877 B13248.133;43040 B13248.96;43230 B13248.97;43348 B13248.98"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11360 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1735859) 67108864, degreeTerms% "11360 1;11365 -1;19773 -1;20736 -1;21314 -1;21459 -1;29285 -1;30163 -1;34122 -1;34546 -1;29297 -1;30185 -1;34144 -1;34557 -1;37580 -1;37766 -1;40674 -1;40792 -1;35320 -1;35561 -1;36313 -1;36557 -1;41610 -1;41771 -1;42527 -1;42711 -1;41619 -1;41782 -1;42537 -1;42723 -1;42976 -1;43040 -1;43295 -1;43348 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11365 B13248.66;19773 B13248.99;20736 B13248.68;21314 B13248.100;21459 B13248.70;29285 B13248.101;30163 B13248.72;34122 B13248.102;34546 B13248.74;29297 B13248.103;30185 B13248.76;34144 B13248.104;34557 B13248.78;37580 B13248.105;37766 B13248.80;40674 B13248.106;40792 B13248.82;35320 B13248.107;35561 B13248.84;36313 B13248.108;36557 B13248.86;41610 B13248.109;41771 B13248.88;42527 B13248.110;42711 B13248.90;41619 B13248.111;41782 B13248.92;42537 B13248.112;42723 B13248.94;42976 B13248.113;43040 B13248.96;43295 B13248.114;43348 B13248.98"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11360 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-571455) 16777216, degreeTerms% "11360 1;11364 -1;20985 -1;21241 -1;21314 -1;21459 -1;33253 -1;33769 -1;34122 -1;34546 -1;33263 -1;33789 -1;34144 -1;34557 -1;40431 -1;40524 -1;40674 -1;40792 -1;35950 -1;36237 -1;36313 -1;36557 -1;42160 -1;42298 -1;42527 -1;42711 -1;42181 -1;42306 -1;42537 -1;42723 -1;43154 -1;43230 -1;43295 -1;43348 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11364 B13248.66;20985 B13248.115;21241 B13248.69;21314 B13248.100;21459 B13248.70;33253 B13248.116;33769 B13248.73;34122 B13248.102;34546 B13248.74;33263 B13248.117;33789 B13248.77;34144 B13248.104;34557 B13248.78;40431 B13248.118;40524 B13248.81;40674 B13248.106;40792 B13248.82;35950 B13248.119;36237 B13248.85;36313 B13248.108;36557 B13248.86;42160 B13248.120;42298 B13248.89;42527 B13248.110;42711 B13248.90;42181 B13248.121;42306 B13248.132;42537 B13248.112;42723 B13248.94;43154 B13248.122;43230 B13248.97;43295 B13248.114;43348 B13248.98"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11360 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-374033) 16777216, degreeTerms% "11360 1;11363 -1;26653 -1;28037 -1;29285 -1;30163 -1;33253 -1;33769 -1;34122 -1;34546 -1;33832 -1;35830 -1;37580 -1;37766 -1;40431 -1;40524 -1;40674 -1;40792 -1;39268 -1;41465 -1;41610 -1;41771 -1;42160 -1;42298 -1;42527 -1;42711 -1;42335 -1;42877 -1;42976 -1;43040 -1;43154 -1;43230 -1;43295 -1;43348 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11363 B13248.66;26653 B13248.124;28037 B13248.143;29285 B13248.101;30163 B13248.72;33253 B13248.116;33769 B13248.73;34122 B13248.102;34546 B13248.74;33832 B13248.125;35830 B13248.79;37580 B13248.105;37766 B13248.80;40431 B13248.118;40524 B13248.81;40674 B13248.106;40792 B13248.82;39268 B13248.126;41465 B13248.146;41610 B13248.109;41771 B13248.88;42160 B13248.120;42298 B13248.89;42527 B13248.110;42711 B13248.90;42335 B13248.127;42877 B13248.133;42976 B13248.113;43040 B13248.96;43154 B13248.122;43230 B13248.97;43295 B13248.114;43348 B13248.98"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11360 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-689393) 33554432, degreeTerms% "11360 1;11362 -1;26700 -1;28050 -1;29297 -1;30185 -1;33263 -1;33789 -1;34144 -1;34557 -1;33832 -1;35830 -1;37580 -1;37766 -1;40431 -1;40524 -1;40674 -1;40792 -1;39333 -1;41476 -1;41619 -1;41782 -1;42181 -1;42306 -1;42537 -1;42723 -1;42335 -1;42877 -1;42976 -1;43040 -1;43154 -1;43230 -1;43295 -1;43348 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11362 B13248.66;26700 B13248.134;28050 B13248.145;29297 B13248.103;30185 B13248.76;33263 B13248.117;33789 B13248.77;34144 B13248.104;34557 B13248.78;33832 B13248.125;35830 B13248.79;37580 B13248.105;37766 B13248.80;40431 B13248.118;40524 B13248.81;40674 B13248.106;40792 B13248.82;39333 B13248.129;41476 B13248.147;41619 B13248.111;41782 B13248.92;42181 B13248.121;42306 B13248.132;42537 B13248.112;42723 B13248.94;42335 B13248.127;42877 B13248.133;42976 B13248.113;43040 B13248.96;43154 B13248.122;43230 B13248.97;43295 B13248.114;43348 B13248.98"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13344
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13360

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11360 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-869795) 33554432, degreeTerms% "11360 1;11361 -1;34887 -1;35120 -1;35320 -1;35561 -1;35950 -1;36237 -1;36313 -1;36557 -1;39268 -1;41465 -1;41610 -1;41771 -1;42160 -1;42298 -1;42527 -1;42711 -1;39333 -1;41476 -1;41619 -1;41782 -1;42181 -1;42306 -1;42537 -1;42723 -1;42335 -1;42877 -1;42976 -1;43040 -1;43154 -1;43230 -1;43295 -1;43348 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11361 B13248.66;34887 B13248.128;35120 B13248.83;35320 B13248.107;35561 B13248.84;35950 B13248.119;36237 B13248.85;36313 B13248.108;36557 B13248.86;39268 B13248.126;41465 B13248.146;41610 B13248.109;41771 B13248.88;42160 B13248.120;42298 B13248.89;42527 B13248.110;42711 B13248.90;39333 B13248.129;41476 B13248.147;41619 B13248.111;41782 B13248.92;42181 B13248.121;42306 B13248.132;42537 B13248.112;42723 B13248.94;42335 B13248.127;42877 B13248.133;42976 B13248.113;43040 B13248.96;43154 B13248.122;43230 B13248.97;43295 B13248.114;43348 B13248.98"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11367 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-411859) 16777216, degreeTerms% "11367 1;11373 -1;19313 -1;20737 -1;21242 -1;21460 -1;28040 -1;30164 -1;33770 -1;34548 -1;28047 -1;30184 -1;33788 -1;34556 -1;35832 -1;37767 -1;40525 -1;40793 -1;35121 -1;35562 -1;36238 -1;36558 -1;41467 -1;41772 -1;42299 -1;42712 -1;41473 -1;41781 -1;42305 -1;42722 -1;42879 -1;43041 -1;43231 -1;43349 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11373 B13248.66;19313 B13248.67;20737 B13248.68;21242 B13248.69;21460 B13248.70;28040 B13248.143;30164 B13248.72;33770 B13248.73;34548 B13248.74;28047 B13248.145;30184 B13248.76;33788 B13248.77;34556 B13248.78;35832 B13248.79;37767 B13248.80;40525 B13248.81;40793 B13248.82;35121 B13248.83;35562 B13248.84;36238 B13248.85;36558 B13248.86;41467 B13248.146;41772 B13248.88;42299 B13248.148;42712 B13248.90;41473 B13248.147;41781 B13248.92;42305 B13248.132;42722 B13248.94;42879 B13248.133;43041 B13248.96;43231 B13248.97;43349 B13248.98"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11367 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-639083) 33554432, degreeTerms% "11367 1;11372 -1;19774 -1;20737 -1;21315 -1;21460 -1;29295 -1;30164 -1;34143 -1;34548 -1;29287 -1;30184 -1;34123 -1;34556 -1;37581 -1;37767 -1;40675 -1;40793 -1;35321 -1;35562 -1;36314 -1;36558 -1;41611 -1;41772 -1;42528 -1;42712 -1;41612 -1;41781 -1;42529 -1;42722 -1;42977 -1;43041 -1;43296 -1;43349 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11372 B13248.66;19774 B13248.149;20737 B13248.68;21315 B13248.150;21460 B13248.70;29295 B13248.101;30164 B13248.72;34143 B13248.102;34548 B13248.74;29287 B13248.103;30184 B13248.76;34123 B13248.104;34556 B13248.78;37581 B13248.105;37767 B13248.80;40675 B13248.106;40793 B13248.82;35321 B13248.151;35562 B13248.84;36314 B13248.152;36558 B13248.86;41611 B13248.109;41772 B13248.88;42528 B13248.110;42712 B13248.90;41612 B13248.139;41781 B13248.92;42529 B13248.140;42722 B13248.94;42977 B13248.113;43041 B13248.96;43296 B13248.114;43349 B13248.98"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11367 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1525505) 67108864, degreeTerms% "11367 1;11371 -1;20986 -1;21242 -1;21315 -1;21460 -1;33254 -1;33770 -1;34143 -1;34548 -1;33262 -1;33788 -1;34123 -1;34556 -1;40432 -1;40525 -1;40675 -1;40793 -1;35951 -1;36238 -1;36314 -1;36558 -1;42162 -1;42299 -1;42528 -1;42712 -1;42179 -1;42305 -1;42529 -1;42722 -1;43155 -1;43231 -1;43296 -1;43349 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11371 B13248.66;20986 B13248.115;21242 B13248.69;21315 B13248.150;21460 B13248.70;33254 B13248.116;33770 B13248.73;34143 B13248.102;34548 B13248.74;33262 B13248.117;33788 B13248.77;34123 B13248.104;34556 B13248.78;40432 B13248.118;40525 B13248.81;40675 B13248.106;40793 B13248.82;35951 B13248.119;36238 B13248.85;36314 B13248.152;36558 B13248.86;42162 B13248.120;42299 B13248.148;42528 B13248.110;42712 B13248.90;42179 B13248.121;42305 B13248.132;42529 B13248.140;42722 B13248.94;43155 B13248.122;43231 B13248.97;43296 B13248.114;43349 B13248.98"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11367 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-517075) 33554432, degreeTerms% "11367 1;11370 -1;26660 -1;28040 -1;29295 -1;30164 -1;33254 -1;33770 -1;34143 -1;34548 -1;33836 -1;35832 -1;37581 -1;37767 -1;40432 -1;40525 -1;40675 -1;40793 -1;39277 -1;41467 -1;41611 -1;41772 -1;42162 -1;42299 -1;42528 -1;42712 -1;42339 -1;42879 -1;42977 -1;43041 -1;43155 -1;43231 -1;43296 -1;43349 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11370 B13248.66;26660 B13248.124;28040 B13248.143;29295 B13248.101;30164 B13248.72;33254 B13248.116;33770 B13248.73;34143 B13248.102;34548 B13248.74;33836 B13248.125;35832 B13248.79;37581 B13248.105;37767 B13248.80;40432 B13248.118;40525 B13248.81;40675 B13248.106;40793 B13248.82;39277 B13248.126;41467 B13248.146;41611 B13248.109;41772 B13248.88;42162 B13248.120;42299 B13248.148;42528 B13248.110;42712 B13248.90;42339 B13248.127;42879 B13248.133;42977 B13248.113;43041 B13248.96;43155 B13248.122;43231 B13248.97;43296 B13248.114;43349 B13248.98"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11367 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-113521) 8388608, degreeTerms% "11367 1;11369 -1;26667 -1;28047 -1;29287 -1;30184 -1;33262 -1;33788 -1;34123 -1;34556 -1;33836 -1;35832 -1;37581 -1;37767 -1;40432 -1;40525 -1;40675 -1;40793 -1;39285 -1;41473 -1;41612 -1;41781 -1;42179 -1;42305 -1;42529 -1;42722 -1;42339 -1;42879 -1;42977 -1;43041 -1;43155 -1;43231 -1;43296 -1;43349 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11369 B13248.66;26667 B13248.134;28047 B13248.145;29287 B13248.103;30184 B13248.76;33262 B13248.117;33788 B13248.77;34123 B13248.104;34556 B13248.78;33836 B13248.125;35832 B13248.79;37581 B13248.105;37767 B13248.80;40432 B13248.118;40525 B13248.81;40675 B13248.106;40793 B13248.82;39285 B13248.129;41473 B13248.147;41612 B13248.139;41781 B13248.92;42179 B13248.121;42305 B13248.132;42529 B13248.140;42722 B13248.94;42339 B13248.127;42879 B13248.133;42977 B13248.113;43041 B13248.96;43155 B13248.122;43231 B13248.97;43296 B13248.114;43349 B13248.98"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11367 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1656771) 67108864, degreeTerms% "11367 1;11368 -1;34888 -1;35121 -1;35321 -1;35562 -1;35951 -1;36238 -1;36314 -1;36558 -1;39277 -1;41467 -1;41611 -1;41772 -1;42162 -1;42299 -1;42528 -1;42712 -1;39285 -1;41473 -1;41612 -1;41781 -1;42179 -1;42305 -1;42529 -1;42722 -1;42339 -1;42879 -1;42977 -1;43041 -1;43155 -1;43231 -1;43296 -1;43349 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11368 B13248.66;34888 B13248.128;35121 B13248.83;35321 B13248.151;35562 B13248.84;35951 B13248.119;36238 B13248.85;36314 B13248.152;36558 B13248.86;39277 B13248.126;41467 B13248.146;41611 B13248.109;41772 B13248.88;42162 B13248.120;42299 B13248.148;42528 B13248.110;42712 B13248.90;39285 B13248.129;41473 B13248.147;41612 B13248.139;41781 B13248.92;42179 B13248.121;42305 B13248.132;42529 B13248.140;42722 B13248.94;42339 B13248.127;42879 B13248.133;42977 B13248.113;43041 B13248.96;43155 B13248.122;43231 B13248.97;43296 B13248.114;43349 B13248.98"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11374 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1915291) 67108864, degreeTerms% "11374 1;11380 -1;19314 -1;20738 -1;21243 -1;21461 -1;28041 -1;30166 -1;33771 -1;34549 -1;28051 -1;30187 -1;33790 -1;34558 -1;35834 -1;37769 -1;40526 -1;40794 -1;35119 -1;35560 -1;36236 -1;36556 -1;41467 -1;41773 -1;42299 -1;42713 -1;41478 -1;41783 -1;42307 -1;42724 -1;42881 -1;43042 -1;43232 -1;43350 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11380 B13248.66;19314 B13248.67;20738 B13248.68;21243 B13248.69;21461 B13248.70;28041 B13248.143;30166 B13248.72;33771 B13248.73;34549 B13248.74;28051 B13248.145;30187 B13248.76;33790 B13248.77;34558 B13248.78;35834 B13248.79;37769 B13248.80;40526 B13248.81;40794 B13248.82;35119 B13248.83;35560 B13248.84;36236 B13248.85;36556 B13248.86;41467 B13248.144;41773 B13248.88;42299 B13248.89;42713 B13248.90;41478 B13248.147;41783 B13248.92;42307 B13248.132;42724 B13248.94;42881 B13248.133;43042 B13248.96;43232 B13248.97;43350 B13248.98"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11374 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-446969) 16777216, degreeTerms% "11374 1;11379 -1;19781 -1;20738 -1;21329 -1;21461 -1;29312 -1;30166 -1;34152 -1;34549 -1;29314 -1;30187 -1;34153 -1;34558 -1;37583 -1;37769 -1;40676 -1;40794 -1;35306 -1;35560 -1;36305 -1;36556 -1;41612 -1;41773 -1;42529 -1;42713 -1;41620 -1;41783 -1;42538 -1;42724 -1;42978 -1;43042 -1;43297 -1;43350 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11379 B13248.66;19781 B13248.99;20738 B13248.68;21329 B13248.100;21461 B13248.70;29312 B13248.101;30166 B13248.72;34152 B13248.102;34549 B13248.74;29314 B13248.103;30187 B13248.76;34153 B13248.104;34558 B13248.78;37583 B13248.105;37769 B13248.80;40676 B13248.106;40794 B13248.82;35306 B13248.107;35560 B13248.84;36305 B13248.108;36556 B13248.86;41612 B13248.109;41773 B13248.88;42529 B13248.110;42713 B13248.90;41620 B13248.111;41783 B13248.92;42538 B13248.112;42724 B13248.94;42978 B13248.113;43042 B13248.96;43297 B13248.114;43350 B13248.98"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11374 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-713497) 33554432, degreeTerms% "11374 1;11378 -1;20987 -1;21243 -1;21329 -1;21461 -1;33255 -1;33771 -1;34152 -1;34549 -1;33264 -1;33790 -1;34153 -1;34558 -1;40433 -1;40526 -1;40676 -1;40794 -1;35949 -1;36236 -1;36305 -1;36556 -1;42161 -1;42299 -1;42529 -1;42713 -1;42180 -1;42307 -1;42538 -1;42724 -1;43156 -1;43232 -1;43297 -1;43350 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11378 B13248.66;20987 B13248.115;21243 B13248.69;21329 B13248.100;21461 B13248.70;33255 B13248.116;33771 B13248.73;34152 B13248.102;34549 B13248.74;33264 B13248.117;33790 B13248.77;34153 B13248.104;34558 B13248.78;40433 B13248.118;40526 B13248.81;40676 B13248.106;40794 B13248.82;35949 B13248.119;36236 B13248.85;36305 B13248.108;36556 B13248.86;42161 B13248.120;42299 B13248.89;42529 B13248.110;42713 B13248.90;42180 B13248.121;42307 B13248.132;42538 B13248.112;42724 B13248.94;43156 B13248.122;43232 B13248.97;43297 B13248.114;43350 B13248.98"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11374 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1261005) 67108864, degreeTerms% "11374 1;11377 -1;26661 -1;28041 -1;29312 -1;30166 -1;33255 -1;33771 -1;34152 -1;34549 -1;33842 -1;35834 -1;37583 -1;37769 -1;40433 -1;40526 -1;40676 -1;40794 -1;39272 -1;41467 -1;41612 -1;41773 -1;42161 -1;42299 -1;42529 -1;42713 -1;42345 -1;42881 -1;42978 -1;43042 -1;43156 -1;43232 -1;43297 -1;43350 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11377 B13248.66;26661 B13248.124;28041 B13248.143;29312 B13248.101;30166 B13248.72;33255 B13248.116;33771 B13248.73;34152 B13248.102;34549 B13248.74;33842 B13248.125;35834 B13248.79;37583 B13248.105;37769 B13248.80;40433 B13248.118;40526 B13248.81;40676 B13248.106;40794 B13248.82;39272 B13248.126;41467 B13248.144;41612 B13248.109;41773 B13248.88;42161 B13248.120;42299 B13248.89;42529 B13248.110;42713 B13248.90;42345 B13248.127;42881 B13248.133;42978 B13248.113;43042 B13248.96;43156 B13248.122;43232 B13248.97;43297 B13248.114;43350 B13248.98"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11374 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-345847) 33554432, degreeTerms% "11374 1;11376 -1;26701 -1;28051 -1;29314 -1;30187 -1;33264 -1;33790 -1;34153 -1;34558 -1;33842 -1;35834 -1;37583 -1;37769 -1;40433 -1;40526 -1;40676 -1;40794 -1;39319 -1;41478 -1;41620 -1;41783 -1;42180 -1;42307 -1;42538 -1;42724 -1;42345 -1;42881 -1;42978 -1;43042 -1;43156 -1;43232 -1;43297 -1;43350 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11376 B13248.66;26701 B13248.134;28051 B13248.145;29314 B13248.103;30187 B13248.76;33264 B13248.117;33790 B13248.77;34153 B13248.104;34558 B13248.78;33842 B13248.125;35834 B13248.79;37583 B13248.105;37769 B13248.80;40433 B13248.118;40526 B13248.81;40676 B13248.106;40794 B13248.82;39319 B13248.129;41478 B13248.147;41620 B13248.111;41783 B13248.92;42180 B13248.121;42307 B13248.132;42538 B13248.112;42724 B13248.94;42345 B13248.127;42881 B13248.133;42978 B13248.113;43042 B13248.96;43156 B13248.122;43232 B13248.97;43297 B13248.114;43350 B13248.98"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11374 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-569645) 16777216, degreeTerms% "11374 1;11375 -1;34886 -1;35119 -1;35306 -1;35560 -1;35949 -1;36236 -1;36305 -1;36556 -1;39272 -1;41467 -1;41612 -1;41773 -1;42161 -1;42299 -1;42529 -1;42713 -1;39319 -1;41478 -1;41620 -1;41783 -1;42180 -1;42307 -1;42538 -1;42724 -1;42345 -1;42881 -1;42978 -1;43042 -1;43156 -1;43232 -1;43297 -1;43350 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11375 B13248.66;34886 B13248.128;35119 B13248.83;35306 B13248.107;35560 B13248.84;35949 B13248.119;36236 B13248.85;36305 B13248.108;36556 B13248.86;39272 B13248.126;41467 B13248.144;41612 B13248.109;41773 B13248.88;42161 B13248.120;42299 B13248.89;42529 B13248.110;42713 B13248.90;39319 B13248.129;41478 B13248.147;41620 B13248.111;41783 B13248.92;42180 B13248.121;42307 B13248.132;42538 B13248.112;42724 B13248.94;42345 B13248.127;42881 B13248.133;42978 B13248.113;43042 B13248.96;43156 B13248.122;43232 B13248.97;43297 B13248.114;43350 B13248.98"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11381 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1311017) 67108864, degreeTerms% "11381 1;11387 -1;19315 -1;20739 -1;21241 -1;21462 -1;28038 -1;30167 -1;33772 -1;34550 -1;28052 -1;30190 -1;33793 -1;34560 -1;35831 -1;37771 -1;40528 -1;40798 -1;35122 -1;35563 -1;36237 -1;36560 -1;41466 -1;41776 -1;42301 -1;42717 -1;41477 -1;41787 -1;42312 -1;42729 -1;42878 -1;43043 -1;43233 -1;43351 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11387 B13248.66;19315 B13248.67;20739 B13248.68;21241 B13248.141;21462 B13248.70;28038 B13248.143;30167 B13248.72;33772 B13248.73;34550 B13248.74;28052 B13248.145;30190 B13248.76;33793 B13248.77;34560 B13248.78;35831 B13248.79;37771 B13248.80;40528 B13248.81;40798 B13248.82;35122 B13248.83;35563 B13248.84;36237 B13248.142;36560 B13248.86;41466 B13248.144;41776 B13248.88;42301 B13248.89;42717 B13248.90;41477 B13248.147;41787 B13248.92;42312 B13248.132;42729 B13248.94;42878 B13248.133;43043 B13248.96;43233 B13248.97;43351 B13248.98"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11381 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1627461) 67108864, degreeTerms% "11381 1;11386 -1;19796 -1;20739 -1;21341 -1;21462 -1;29323 -1;30167 -1;34170 -1;34550 -1;29336 -1;30190 -1;34178 -1;34560 -1;37585 -1;37771 -1;40680 -1;40798 -1;35336 -1;35563 -1;36333 -1;36560 -1;41615 -1;41776 -1;42533 -1;42717 -1;41624 -1;41787 -1;42543 -1;42729 -1;42982 -1;43043 -1;43298 -1;43351 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11386 B13248.66;19796 B13248.99;20739 B13248.68;21341 B13248.100;21462 B13248.70;29323 B13248.101;30167 B13248.72;34170 B13248.102;34550 B13248.74;29336 B13248.103;30190 B13248.76;34178 B13248.104;34560 B13248.78;37585 B13248.105;37771 B13248.80;40680 B13248.106;40798 B13248.82;35336 B13248.107;35563 B13248.84;36333 B13248.108;36560 B13248.86;41615 B13248.109;41776 B13248.88;42533 B13248.110;42717 B13248.90;41624 B13248.111;41787 B13248.92;42543 B13248.112;42729 B13248.94;42982 B13248.113;43043 B13248.96;43298 B13248.114;43351 B13248.98"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11381 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-134805) 16777216, degreeTerms% "11381 1;11385 -1;20965 -1;21241 -1;21341 -1;21462 -1;33256 -1;33772 -1;34170 -1;34550 -1;33267 -1;33793 -1;34178 -1;34560 -1;40435 -1;40528 -1;40680 -1;40798 -1;35930 -1;36237 -1;36333 -1;36560 -1;42164 -1;42301 -1;42533 -1;42717 -1;42184 -1;42312 -1;42543 -1;42729 -1;43157 -1;43233 -1;43298 -1;43351 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11385 B13248.66;20965 B13248.115;21241 B13248.141;21341 B13248.100;21462 B13248.70;33256 B13248.116;33772 B13248.73;34170 B13248.102;34550 B13248.74;33267 B13248.117;33793 B13248.77;34178 B13248.104;34560 B13248.78;40435 B13248.118;40528 B13248.81;40680 B13248.106;40798 B13248.82;35930 B13248.119;36237 B13248.142;36333 B13248.108;36560 B13248.86;42164 B13248.120;42301 B13248.89;42533 B13248.110;42717 B13248.90;42184 B13248.121;42312 B13248.132;42543 B13248.112;42729 B13248.94;43157 B13248.122;43233 B13248.97;43298 B13248.114;43351 B13248.98"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13360
end
