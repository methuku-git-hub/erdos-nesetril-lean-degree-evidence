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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014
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
namespace EN.Certificate.ReplayDegreeRows.Rows13120

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11095 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-122733) 2097152, degreeTerms% "11095 1;11096 -1;30517 -1;35050 -1;35267 -1;35502 -1;35690 -1;36172 -1;36262 -1;36460 -1;33547 -1;41153 -1;41551 -1;41655 -1;42093 -1;42228 -1;42459 -1;42579 -1;33582 -1;41178 -1;41552 -1;41656 -1;42095 -1;42230 -1;42460 -1;42580 -1;36408 -1;42364 -1;42919 -1;42969 -1;43073 -1;43100 -1;43169 -1;43245 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11096 B13056.71;30517 B13056.133;35050 B13056.88;35267 B13056.112;35502 B13056.89;35690 B13056.124;36172 B13056.90;36262 B13056.113;36460 B13056.91;33547 B13056.131;41153 B13056.92;41551 B13056.114;41655 B13056.93;42093 B13056.125;42228 B13056.94;42459 B13056.115;42579 B13056.95;33582 B13056.134;41178 B13056.96;41552 B13056.116;41656 B13056.97;42095 B13056.126;42230 B13056.98;42460 B13056.117;42580 B13056.99;36408 B13056.132;42364 B13056.100;42919 B13056.118;42969 B13056.101;43073 B13056.127;43100 B13056.102;43169 B13056.119;43245 B13056.103"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11102 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-236855) 33554432, degreeTerms% "11102 1;11107 -1;19264 -1;20694 -1;21194 -1;21420 -1;27993 -2;30086 -2;33669 -2;34466 -2;35745 -1;37721 -1;40471 -1;40708 -1;35049 -1;35501 -1;36171 -1;36459 -1;41176 -2;41657 -2;42229 -2;42581 -2;42385 -1;42970 -1;43101 -1;43246 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11107 B13056.71;19264 B13056.72;20694 B13056.73;21194 B13056.74;21420 B13056.75;27993 B13056.76;30086 B13056.77;33669 B13056.78;34466 B13056.79;27993 B13056.80;30086 B13056.81;33669 B13056.82;34466 B13056.83;35745 B13056.84;37721 B13056.85;40471 B13056.86;40708 B13056.87;35049 B13056.88;35501 B13056.89;36171 B13056.90;36459 B13056.91;41176 B13056.92;41657 B13056.93;42229 B13056.94;42581 B13056.95;41176 B13056.96;41657 B13056.97;42229 B13056.98;42581 B13056.99;42385 B13056.100;42970 B13056.101;43101 B13056.102;43246 B13056.103"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11102 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2409343) 67108864, degreeTerms% "11102 1;11106 -1;19738 -1;20694 -1;21284 -1;21420 -1;29235 -2;30086 -2;34060 -2;34466 -2;37560 -1;37721 -1;40630 -1;40708 -1;35253 -1;35501 -1;36254 -1;36459 -1;41553 -2;41657 -2;42461 -2;42581 -2;42920 -1;42970 -1;43170 -1;43246 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11106 B13056.71;19738 B13056.104;20694 B13056.73;21284 B13056.138;21420 B13056.75;29235 B13056.106;30086 B13056.77;34060 B13056.107;34466 B13056.79;29235 B13056.108;30086 B13056.81;34060 B13056.109;34466 B13056.83;37560 B13056.110;37721 B13056.85;40630 B13056.111;40708 B13056.87;35253 B13056.112;35501 B13056.89;36254 B13056.139;36459 B13056.91;41553 B13056.114;41657 B13056.93;42461 B13056.115;42581 B13056.95;41553 B13056.116;41657 B13056.97;42461 B13056.117;42581 B13056.99;42920 B13056.118;42970 B13056.101;43170 B13056.119;43246 B13056.103"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11102 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-628237) 67108864, degreeTerms% "11102 1;11105 -1;20829 -1;21194 -1;21284 -1;21420 -1;33167 -2;33669 -2;34060 -2;34466 -2;40369 -1;40471 -1;40630 -1;40708 -1;35689 -1;36171 -1;36254 -1;36459 -1;42094 -2;42229 -2;42461 -2;42581 -2;43074 -1;43101 -1;43170 -1;43246 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11105 B13056.71;20829 B13056.120;21194 B13056.74;21284 B13056.138;21420 B13056.75;33167 B13056.121;33669 B13056.78;34060 B13056.107;34466 B13056.79;33167 B13056.122;33669 B13056.82;34060 B13056.109;34466 B13056.83;40369 B13056.123;40471 B13056.86;40630 B13056.111;40708 B13056.87;35689 B13056.124;36171 B13056.90;36254 B13056.139;36459 B13056.91;42094 B13056.125;42229 B13056.94;42461 B13056.115;42581 B13056.95;42094 B13056.126;42229 B13056.98;42461 B13056.117;42581 B13056.99;43074 B13056.127;43101 B13056.102;43170 B13056.119;43246 B13056.103"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11102 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-513471) 33554432, degreeTerms% "11102 1;11104 -1;26154 -1;27993 -1;29235 -1;30086 -1;33167 -1;33669 -1;34060 -1;34466 -1;29940 -1;35745 -1;37560 -1;37721 -1;40369 -1;40471 -1;40630 -1;40708 -1;33568 -1;41176 -1;41553 -1;41657 -1;42094 -1;42229 -1;42461 -1;42581 -1;36414 -1;42385 -1;42920 -1;42970 -1;43074 -1;43101 -1;43170 -1;43246 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11104 B13056.128;26154 B13056.129;27993 B13056.76;29235 B13056.106;30086 B13056.77;33167 B13056.121;33669 B13056.78;34060 B13056.107;34466 B13056.79;29940 B13056.130;35745 B13056.84;37560 B13056.110;37721 B13056.85;40369 B13056.123;40471 B13056.86;40630 B13056.111;40708 B13056.87;33568 B13056.131;41176 B13056.92;41553 B13056.114;41657 B13056.93;42094 B13056.125;42229 B13056.94;42461 B13056.115;42581 B13056.95;36414 B13056.132;42385 B13056.100;42920 B13056.118;42970 B13056.101;43074 B13056.127;43101 B13056.102;43170 B13056.119;43246 B13056.103"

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

noncomputable def row5 : WeightedRow := ⟨mkRat (-513471) 33554432, degreeTerms% "11102 1;11104 -1;26154 -1;27993 -1;29235 -1;30086 -1;33167 -1;33669 -1;34060 -1;34466 -1;29940 -1;35745 -1;37560 -1;37721 -1;40369 -1;40471 -1;40630 -1;40708 -1;33568 -1;41176 -1;41553 -1;41657 -1;42094 -1;42229 -1;42461 -1;42581 -1;36414 -1;42385 -1;42920 -1;42970 -1;43074 -1;43101 -1;43170 -1;43246 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11102 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-899) 67108864, degreeTerms% "11102 1;11103 -1;30497 -1;35049 -1;35253 -1;35501 -1;35689 -1;36171 -1;36254 -1;36459 -1;33568 -2;41176 -2;41553 -2;41657 -2;42094 -2;42229 -2;42461 -2;42581 -2;36414 -1;42385 -1;42920 -1;42970 -1;43074 -1;43101 -1;43170 -1;43246 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11103 B13056.71;30497 B13056.133;35049 B13056.88;35253 B13056.112;35501 B13056.89;35689 B13056.124;36171 B13056.90;36254 B13056.139;36459 B13056.91;33568 B13056.131;41176 B13056.92;41553 B13056.114;41657 B13056.93;42094 B13056.125;42229 B13056.94;42461 B13056.115;42581 B13056.95;33568 B13056.134;41176 B13056.96;41553 B13056.116;41657 B13056.97;42094 B13056.126;42229 B13056.98;42461 B13056.117;42581 B13056.99;36414 B13056.132;42385 B13056.100;42920 B13056.118;42970 B13056.101;43074 B13056.127;43101 B13056.102;43170 B13056.119;43246 B13056.103"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11108 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (15145) 2097152, degreeTerms% "11108 1;11114 -1;19265 -1;20695 -1;21191 -1;21421 -1;27990 -1;30087 -1;33670 -1;34467 -1;27994 -1;30089 -1;33672 -1;34468 -1;35743 -1;37723 -1;40473 -1;40711 -1;35051 -1;35503 -1;36170 -1;36462 -1;41160 -1;41660 -1;42232 -1;42585 -1;41179 -1;41661 -1;42233 -1;42586 -1;42371 -1;42971 -1;43102 -1;43247 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11114 B13056.71;19265 B13056.72;20695 B13056.73;21191 B13056.74;21421 B13056.75;27990 B13056.76;30087 B13056.77;33670 B13056.78;34467 B13056.79;27994 B13056.80;30089 B13056.81;33672 B13056.82;34468 B13056.83;35743 B13056.84;37723 B13056.85;40473 B13056.86;40711 B13056.87;35051 B13056.88;35503 B13056.89;36170 B13056.90;36462 B13056.91;41160 B13056.92;41660 B13056.93;42232 B13056.94;42585 B13056.95;41179 B13056.96;41661 B13056.97;42233 B13056.98;42586 B13056.99;42371 B13056.100;42971 B13056.101;43102 B13056.102;43247 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11108 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-72201) 4194304, degreeTerms% "11108 1;11113 -1;19750 -1;20695 -1;21290 -1;21421 -1;29251 -1;30087 -1;34072 -1;34467 -1;29253 -1;30089 -1;34074 -1;34468 -1;37562 -1;37723 -1;40633 -1;40711 -1;35277 -1;35503 -1;36269 -1;36462 -1;41556 -1;41660 -1;42465 -1;42585 -1;41557 -1;41661 -1;42466 -1;42586 -1;42921 -1;42971 -1;43171 -1;43247 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11113 B13056.71;19750 B13056.104;20695 B13056.73;21290 B13056.138;21421 B13056.75;29251 B13056.106;30087 B13056.77;34072 B13056.107;34467 B13056.79;29253 B13056.108;30089 B13056.81;34074 B13056.109;34468 B13056.83;37562 B13056.110;37723 B13056.85;40633 B13056.111;40711 B13056.87;35277 B13056.112;35503 B13056.89;36269 B13056.139;36462 B13056.91;41556 B13056.114;41660 B13056.93;42465 B13056.115;42585 B13056.95;41557 B13056.116;41661 B13056.97;42466 B13056.117;42586 B13056.99;42921 B13056.118;42971 B13056.101;43171 B13056.119;43247 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11108 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1233973) 67108864, degreeTerms% "11108 1;11112 -1;20824 -1;21191 -1;21290 -1;21421 -1;33168 -1;33670 -1;34072 -1;34467 -1;33170 -1;33672 -1;34074 -1;34468 -1;40371 -1;40473 -1;40633 -1;40711 -1;35686 -1;36170 -1;36269 -1;36462 -1;42097 -1;42232 -1;42465 -1;42585 -1;42098 -1;42233 -1;42466 -1;42586 -1;43075 -1;43102 -1;43171 -1;43247 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11112 B13056.71;20824 B13056.120;21191 B13056.74;21290 B13056.138;21421 B13056.75;33168 B13056.121;33670 B13056.78;34072 B13056.107;34467 B13056.79;33170 B13056.122;33672 B13056.82;34074 B13056.109;34468 B13056.83;40371 B13056.123;40473 B13056.86;40633 B13056.111;40711 B13056.87;35686 B13056.124;36170 B13056.90;36269 B13056.139;36462 B13056.91;42097 B13056.125;42232 B13056.94;42465 B13056.115;42585 B13056.95;42098 B13056.126;42233 B13056.98;42466 B13056.117;42586 B13056.99;43075 B13056.140;43102 B13056.102;43171 B13056.119;43247 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11108 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (692895) 33554432, degreeTerms% "11108 1;11111 -1;26129 -1;27990 -1;29251 -1;30087 -1;33168 -1;33670 -1;34072 -1;34467 -1;29929 -1;35743 -1;37562 -1;37723 -1;40371 -1;40473 -1;40633 -1;40711 -1;33538 -1;41160 -1;41556 -1;41660 -1;42097 -1;42232 -1;42465 -1;42585 -1;36400 -1;42371 -1;42921 -1;42971 -1;43075 -1;43102 -1;43171 -1;43247 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11111 B13056.71;26129 B13056.129;27990 B13056.76;29251 B13056.106;30087 B13056.77;33168 B13056.121;33670 B13056.78;34072 B13056.107;34467 B13056.79;29929 B13056.130;35743 B13056.84;37562 B13056.110;37723 B13056.85;40371 B13056.123;40473 B13056.86;40633 B13056.111;40711 B13056.87;33538 B13056.131;41160 B13056.92;41556 B13056.114;41660 B13056.93;42097 B13056.125;42232 B13056.94;42465 B13056.115;42585 B13056.95;36400 B13056.132;42371 B13056.100;42921 B13056.118;42971 B13056.101;43075 B13056.140;43102 B13056.102;43171 B13056.119;43247 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11108 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3931) 1048576, degreeTerms% "11108 1;11110 -1;26153 -1;27994 -1;29253 -1;30089 -1;33170 -1;33672 -1;34074 -1;34468 -1;29929 -1;35743 -1;37562 -1;37723 -1;40371 -1;40473 -1;40633 -1;40711 -1;33580 -1;41179 -1;41557 -1;41661 -1;42098 -1;42233 -1;42466 -1;42586 -1;36400 -1;42371 -1;42921 -1;42971 -1;43075 -1;43102 -1;43171 -1;43247 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11110 B13056.71;26153 B13056.136;27994 B13056.80;29253 B13056.108;30089 B13056.81;33170 B13056.122;33672 B13056.82;34074 B13056.109;34468 B13056.83;29929 B13056.130;35743 B13056.84;37562 B13056.110;37723 B13056.85;40371 B13056.123;40473 B13056.86;40633 B13056.111;40711 B13056.87;33580 B13056.134;41179 B13056.96;41557 B13056.116;41661 B13056.97;42098 B13056.126;42233 B13056.98;42466 B13056.117;42586 B13056.99;36400 B13056.132;42371 B13056.100;42921 B13056.118;42971 B13056.101;43075 B13056.140;43102 B13056.102;43171 B13056.119;43247 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11108 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (989471) 67108864, degreeTerms% "11108 1;11109 -1;30514 -1;35051 -1;35277 -1;35503 -1;35686 -1;36170 -1;36269 -1;36462 -1;33538 -1;41160 -1;41556 -1;41660 -1;42097 -1;42232 -1;42465 -1;42585 -1;33580 -1;41179 -1;41557 -1;41661 -1;42098 -1;42233 -1;42466 -1;42586 -1;36400 -1;42371 -1;42921 -1;42971 -1;43075 -1;43102 -1;43171 -1;43247 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11109 B13056.71;30514 B13056.133;35051 B13056.88;35277 B13056.112;35503 B13056.89;35686 B13056.124;36170 B13056.90;36269 B13056.139;36462 B13056.91;33538 B13056.131;41160 B13056.92;41556 B13056.114;41660 B13056.93;42097 B13056.125;42232 B13056.94;42465 B13056.115;42585 B13056.95;33580 B13056.134;41179 B13056.96;41557 B13056.116;41661 B13056.97;42098 B13056.126;42233 B13056.98;42466 B13056.117;42586 B13056.99;36400 B13056.132;42371 B13056.100;42921 B13056.118;42971 B13056.101;43075 B13056.140;43102 B13056.102;43171 B13056.119;43247 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11115 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (1093821) 67108864, degreeTerms% "11115 1;11121 -1;19266 -1;20696 -1;21195 -1;21422 -1;27965 -1;30067 -1;33674 -1;34470 -1;27976 -1;30090 -1;33695 -1;34482 -1;35726 -1;37696 -1;40475 -1;40712 -1;35066 -1;35513 -1;36189 -1;36481 -1;41143 -1;41662 -1;42236 -1;42587 -1;41166 -1;41673 -1;42243 -1;42599 -1;42334 -1;42972 -1;43103 -1;43248 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11121 B13056.71;19266 B13056.72;20696 B13056.73;21195 B13056.74;21422 B13056.75;27965 B13056.76;30067 B13056.77;33674 B13056.78;34470 B13056.79;27976 B13056.80;30090 B13056.81;33695 B13056.82;34482 B13056.83;35726 B13056.84;37696 B13056.85;40475 B13056.86;40712 B13056.87;35066 B13056.88;35513 B13056.89;36189 B13056.90;36481 B13056.91;41143 B13056.141;41662 B13056.93;42236 B13056.94;42587 B13056.95;41166 B13056.135;41673 B13056.97;42243 B13056.142;42599 B13056.99;42334 B13056.100;42972 B13056.101;43103 B13056.102;43248 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11115 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1141829) 67108864, degreeTerms% "11115 1;11120 -1;19751 -1;20696 -1;21292 -1;21422 -1;29241 -1;30067 -1;34076 -1;34470 -1;29254 -1;30090 -1;34083 -1;34482 -1;37545 -1;37696 -1;40634 -1;40712 -1;35283 -1;35513 -1;36276 -1;36481 -1;41558 -1;41662 -1;42467 -1;42587 -1;41568 -1;41673 -1;42478 -1;42599 -1;42922 -1;42972 -1;43172 -1;43248 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11120 B13056.71;19751 B13056.104;20696 B13056.73;21292 B13056.105;21422 B13056.75;29241 B13056.106;30067 B13056.77;34076 B13056.107;34470 B13056.79;29254 B13056.108;30090 B13056.81;34083 B13056.109;34482 B13056.83;37545 B13056.110;37696 B13056.85;40634 B13056.111;40712 B13056.87;35283 B13056.112;35513 B13056.89;36276 B13056.113;36481 B13056.91;41558 B13056.114;41662 B13056.93;42467 B13056.115;42587 B13056.95;41568 B13056.116;41673 B13056.97;42478 B13056.117;42599 B13056.99;42922 B13056.118;42972 B13056.101;43172 B13056.119;43248 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11115 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (116329) 16777216, degreeTerms% "11115 1;11119 -1;20844 -1;21195 -1;21292 -1;21422 -1;33172 -1;33674 -1;34076 -1;34470 -1;33182 -1;33695 -1;34083 -1;34482 -1;40373 -1;40475 -1;40634 -1;40712 -1;35713 -1;36189 -1;36276 -1;36481 -1;42101 -1;42236 -1;42467 -1;42587 -1;42116 -1;42243 -1;42478 -1;42599 -1;43076 -1;43103 -1;43172 -1;43248 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11119 B13056.71;20844 B13056.120;21195 B13056.74;21292 B13056.105;21422 B13056.75;33172 B13056.121;33674 B13056.78;34076 B13056.107;34470 B13056.79;33182 B13056.122;33695 B13056.82;34083 B13056.109;34482 B13056.83;40373 B13056.123;40475 B13056.86;40634 B13056.111;40712 B13056.87;35713 B13056.124;36189 B13056.90;36276 B13056.113;36481 B13056.91;42101 B13056.125;42236 B13056.94;42467 B13056.115;42587 B13056.95;42116 B13056.126;42243 B13056.142;42478 B13056.117;42599 B13056.99;43076 B13056.140;43103 B13056.102;43172 B13056.119;43248 B13056.103"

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

end EN.Certificate.ReplayDegreeRows.Rows13120
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13136

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11115 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1160609) 67108864, degreeTerms% "11115 1;11118 -1;26106 -1;27965 -1;29241 -1;30067 -1;33172 -1;33674 -1;34076 -1;34470 -1;29904 -1;35726 -1;37545 -1;37696 -1;40373 -1;40475 -1;40634 -1;40712 -1;33518 -1;41143 -1;41558 -1;41662 -1;42101 -1;42236 -1;42467 -1;42587 -1;36385 -1;42334 -1;42922 -1;42972 -1;43076 -1;43103 -1;43172 -1;43248 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11118 B13056.71;26106 B13056.129;27965 B13056.76;29241 B13056.106;30067 B13056.77;33172 B13056.121;33674 B13056.78;34076 B13056.107;34470 B13056.79;29904 B13056.130;35726 B13056.84;37545 B13056.110;37696 B13056.85;40373 B13056.123;40475 B13056.86;40634 B13056.111;40712 B13056.87;33518 B13056.131;41143 B13056.141;41558 B13056.114;41662 B13056.93;42101 B13056.125;42236 B13056.94;42467 B13056.115;42587 B13056.95;36385 B13056.132;42334 B13056.100;42922 B13056.118;42972 B13056.101;43076 B13056.140;43103 B13056.102;43172 B13056.119;43248 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11115 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (242665) 33554432, degreeTerms% "11115 1;11117 -1;26140 -1;27976 -1;29254 -1;30090 -1;33182 -1;33695 -1;34083 -1;34482 -1;29904 -1;35726 -1;37545 -1;37696 -1;40373 -1;40475 -1;40634 -1;40712 -1;33574 -1;41166 -1;41568 -1;41673 -1;42116 -1;42243 -1;42478 -1;42599 -1;36385 -1;42334 -1;42922 -1;42972 -1;43076 -1;43103 -1;43172 -1;43248 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11117 B13056.71;26140 B13056.136;27976 B13056.80;29254 B13056.108;30090 B13056.81;33182 B13056.122;33695 B13056.82;34083 B13056.109;34482 B13056.83;29904 B13056.130;35726 B13056.84;37545 B13056.110;37696 B13056.85;40373 B13056.123;40475 B13056.86;40634 B13056.111;40712 B13056.87;33574 B13056.134;41166 B13056.135;41568 B13056.116;41673 B13056.97;42116 B13056.126;42243 B13056.142;42478 B13056.117;42599 B13056.99;36385 B13056.132;42334 B13056.100;42922 B13056.118;42972 B13056.101;43076 B13056.140;43103 B13056.102;43172 B13056.119;43248 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11115 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (1244301) 67108864, degreeTerms% "11115 1;11116 -1;30503 -1;35066 -1;35283 -1;35513 -1;35713 -1;36189 -1;36276 -1;36481 -1;33518 -1;41143 -1;41558 -1;41662 -1;42101 -1;42236 -1;42467 -1;42587 -1;33574 -1;41166 -1;41568 -1;41673 -1;42116 -1;42243 -1;42478 -1;42599 -1;36385 -1;42334 -1;42922 -1;42972 -1;43076 -1;43103 -1;43172 -1;43248 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11116 B13056.71;30503 B13056.133;35066 B13056.88;35283 B13056.112;35513 B13056.89;35713 B13056.124;36189 B13056.90;36276 B13056.113;36481 B13056.91;33518 B13056.131;41143 B13056.141;41558 B13056.114;41662 B13056.93;42101 B13056.125;42236 B13056.94;42467 B13056.115;42587 B13056.95;33574 B13056.134;41166 B13056.135;41568 B13056.116;41673 B13056.97;42116 B13056.126;42243 B13056.142;42478 B13056.117;42599 B13056.99;36385 B13056.132;42334 B13056.100;42922 B13056.118;42972 B13056.101;43076 B13056.140;43103 B13056.102;43172 B13056.119;43248 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11122 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (196835) 8388608, degreeTerms% "11122 1;11127 -1;19267 -1;20697 -1;21196 -1;21423 -1;27966 -2;30069 -2;33676 -2;34472 -2;35727 -1;37697 -1;40476 -1;40713 -1;35067 -1;35514 -1;36190 -1;36482 -1;41146 -2;41663 -2;42237 -2;42588 -2;42338 -1;42973 -1;43104 -1;43249 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11127 B13056.71;19267 B13056.72;20697 B13056.73;21196 B13056.74;21423 B13056.75;27966 B13056.76;30069 B13056.77;33676 B13056.78;34472 B13056.79;27966 B13056.80;30069 B13056.81;33676 B13056.82;34472 B13056.83;35727 B13056.84;37697 B13056.85;40476 B13056.86;40713 B13056.87;35067 B13056.88;35514 B13056.89;36190 B13056.90;36482 B13056.91;41146 B13056.141;41663 B13056.93;42237 B13056.143;42588 B13056.95;41146 B13056.135;41663 B13056.97;42237 B13056.142;42588 B13056.99;42338 B13056.100;42973 B13056.101;43104 B13056.102;43249 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11122 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3241) 33554432, degreeTerms% "11122 1;11126 -1;19752 -1;20697 -1;21293 -1;21423 -1;29243 -2;30069 -2;34077 -2;34472 -2;37546 -1;37697 -1;40635 -1;40713 -1;35284 -1;35514 -1;36277 -1;36482 -1;41559 -2;41663 -2;42468 -2;42588 -2;42923 -1;42973 -1;43173 -1;43249 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11126 B13056.71;19752 B13056.104;20697 B13056.73;21293 B13056.105;21423 B13056.75;29243 B13056.106;30069 B13056.77;34077 B13056.107;34472 B13056.79;29243 B13056.108;30069 B13056.81;34077 B13056.109;34472 B13056.83;37546 B13056.110;37697 B13056.85;40635 B13056.111;40713 B13056.87;35284 B13056.112;35514 B13056.89;36277 B13056.113;36482 B13056.91;41559 B13056.114;41663 B13056.93;42468 B13056.115;42588 B13056.95;41559 B13056.116;41663 B13056.97;42468 B13056.117;42588 B13056.99;42923 B13056.118;42973 B13056.101;43173 B13056.119;43249 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11122 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-794123) 33554432, degreeTerms% "11122 1;11125 -1;20845 -1;21196 -1;21293 -1;21423 -1;33173 -2;33676 -2;34077 -2;34472 -2;40374 -1;40476 -1;40635 -1;40713 -1;35714 -1;36190 -1;36277 -1;36482 -1;42103 -2;42237 -2;42468 -2;42588 -2;43077 -1;43104 -1;43173 -1;43249 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11125 B13056.71;20845 B13056.120;21196 B13056.74;21293 B13056.105;21423 B13056.75;33173 B13056.121;33676 B13056.78;34077 B13056.107;34472 B13056.79;33173 B13056.122;33676 B13056.82;34077 B13056.109;34472 B13056.83;40374 B13056.123;40476 B13056.86;40635 B13056.111;40713 B13056.87;35714 B13056.124;36190 B13056.90;36277 B13056.113;36482 B13056.91;42103 B13056.125;42237 B13056.143;42468 B13056.115;42588 B13056.95;42103 B13056.126;42237 B13056.142;42468 B13056.117;42588 B13056.99;43077 B13056.127;43104 B13056.102;43173 B13056.119;43249 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11122 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-5071) 33554432, degreeTerms% "11122 1;11124 -1;26110 -1;27966 -1;29243 -1;30069 -1;33173 -1;33676 -1;34077 -1;34472 -1;29908 -1;35727 -1;37546 -1;37697 -1;40374 -1;40476 -1;40635 -1;40713 -1;33525 -1;41146 -1;41559 -1;41663 -1;42103 -1;42237 -1;42468 -1;42588 -1;36388 -1;42338 -1;42923 -1;42973 -1;43077 -1;43104 -1;43173 -1;43249 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11124 B13056.128;26110 B13056.129;27966 B13056.76;29243 B13056.106;30069 B13056.77;33173 B13056.121;33676 B13056.78;34077 B13056.107;34472 B13056.79;29908 B13056.130;35727 B13056.84;37546 B13056.110;37697 B13056.85;40374 B13056.123;40476 B13056.86;40635 B13056.111;40713 B13056.87;33525 B13056.131;41146 B13056.141;41559 B13056.114;41663 B13056.93;42103 B13056.125;42237 B13056.143;42468 B13056.115;42588 B13056.95;36388 B13056.132;42338 B13056.100;42923 B13056.118;42973 B13056.101;43077 B13056.127;43104 B13056.102;43173 B13056.119;43249 B13056.103"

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

noncomputable def row7 : WeightedRow := ⟨mkRat (-5071) 33554432, degreeTerms% "11122 1;11124 -1;26110 -1;27966 -1;29243 -1;30069 -1;33173 -1;33676 -1;34077 -1;34472 -1;29908 -1;35727 -1;37546 -1;37697 -1;40374 -1;40476 -1;40635 -1;40713 -1;33525 -1;41146 -1;41559 -1;41663 -1;42103 -1;42237 -1;42468 -1;42588 -1;36388 -1;42338 -1;42923 -1;42973 -1;43077 -1;43104 -1;43173 -1;43249 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11122 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1194813) 33554432, degreeTerms% "11122 1;11123 -1;30506 -1;35067 -1;35284 -1;35514 -1;35714 -1;36190 -1;36277 -1;36482 -1;33525 -2;41146 -2;41559 -2;41663 -2;42103 -2;42237 -2;42468 -2;42588 -2;36388 -1;42338 -1;42923 -1;42973 -1;43077 -1;43104 -1;43173 -1;43249 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11123 B13056.71;30506 B13056.133;35067 B13056.88;35284 B13056.112;35514 B13056.89;35714 B13056.124;36190 B13056.90;36277 B13056.113;36482 B13056.91;33525 B13056.131;41146 B13056.141;41559 B13056.114;41663 B13056.93;42103 B13056.125;42237 B13056.143;42468 B13056.115;42588 B13056.95;33525 B13056.134;41146 B13056.135;41559 B13056.116;41663 B13056.97;42103 B13056.126;42237 B13056.142;42468 B13056.117;42588 B13056.99;36388 B13056.132;42338 B13056.100;42923 B13056.118;42973 B13056.101;43077 B13056.127;43104 B13056.102;43173 B13056.119;43249 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11128 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (2969959) 67108864, degreeTerms% "11128 1;11134 -1;19268 -1;20698 -1;21197 -1;21424 -1;27968 -1;30071 -1;33677 -1;34473 -1;27978 -1;30092 -1;33696 -1;34483 -1;35728 -1;37700 -1;40477 -1;40714 -1;35055 -1;35507 -1;36176 -1;36474 -1;41146 -1;41664 -1;42237 -1;42589 -1;41167 -1;41674 -1;42244 -1;42600 -1;42342 -1;42974 -1;43105 -1;43250 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11134 B13056.71;19268 B13056.72;20698 B13056.73;21197 B13056.74;21424 B13056.75;27968 B13056.76;30071 B13056.77;33677 B13056.78;34473 B13056.79;27978 B13056.80;30092 B13056.81;33696 B13056.82;34483 B13056.83;35728 B13056.84;37700 B13056.85;40477 B13056.86;40714 B13056.87;35055 B13056.88;35507 B13056.89;36176 B13056.90;36474 B13056.91;41146 B13056.92;41664 B13056.93;42237 B13056.94;42589 B13056.95;41167 B13056.135;41674 B13056.97;42244 B13056.98;42600 B13056.99;42342 B13056.100;42974 B13056.101;43105 B13056.102;43250 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11128 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (198421) 8388608, degreeTerms% "11128 1;11133 -1;19753 -1;20698 -1;21294 -1;21424 -1;29244 -1;30071 -1;34078 -1;34473 -1;29255 -1;30092 -1;34084 -1;34483 -1;37548 -1;37700 -1;40636 -1;40714 -1;35280 -1;35507 -1;36272 -1;36474 -1;41560 -1;41664 -1;42469 -1;42589 -1;41569 -1;41674 -1;42479 -1;42600 -1;42924 -1;42974 -1;43174 -1;43250 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11133 B13056.71;19753 B13056.104;20698 B13056.73;21294 B13056.105;21424 B13056.75;29244 B13056.106;30071 B13056.77;34078 B13056.107;34473 B13056.79;29255 B13056.108;30092 B13056.81;34084 B13056.109;34483 B13056.83;37548 B13056.110;37700 B13056.85;40636 B13056.111;40714 B13056.87;35280 B13056.112;35507 B13056.89;36272 B13056.113;36474 B13056.91;41560 B13056.114;41664 B13056.93;42469 B13056.115;42589 B13056.95;41569 B13056.116;41674 B13056.97;42479 B13056.117;42600 B13056.99;42924 B13056.118;42974 B13056.101;43174 B13056.119;43250 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11128 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1950875) 67108864, degreeTerms% "11128 1;11132 -1;20846 -1;21197 -1;21294 -1;21424 -1;33174 -1;33677 -1;34078 -1;34473 -1;33183 -1;33696 -1;34084 -1;34483 -1;40375 -1;40477 -1;40636 -1;40714 -1;35709 -1;36176 -1;36272 -1;36474 -1;42102 -1;42237 -1;42469 -1;42589 -1;42108 -1;42244 -1;42479 -1;42600 -1;43078 -1;43105 -1;43174 -1;43250 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11132 B13056.71;20846 B13056.120;21197 B13056.74;21294 B13056.105;21424 B13056.75;33174 B13056.121;33677 B13056.78;34078 B13056.107;34473 B13056.79;33183 B13056.122;33696 B13056.82;34084 B13056.109;34483 B13056.83;40375 B13056.123;40477 B13056.86;40636 B13056.111;40714 B13056.87;35709 B13056.124;36176 B13056.90;36272 B13056.113;36474 B13056.91;42102 B13056.125;42237 B13056.94;42469 B13056.115;42589 B13056.95;42108 B13056.126;42244 B13056.98;42479 B13056.117;42600 B13056.99;43078 B13056.127;43105 B13056.102;43174 B13056.119;43250 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11128 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (791103) 33554432, degreeTerms% "11128 1;11131 -1;26111 -1;27968 -1;29244 -1;30071 -1;33174 -1;33677 -1;34078 -1;34473 -1;29912 -1;35728 -1;37548 -1;37700 -1;40375 -1;40477 -1;40636 -1;40714 -1;33522 -1;41146 -1;41560 -1;41664 -1;42102 -1;42237 -1;42469 -1;42589 -1;36391 -1;42342 -1;42924 -1;42974 -1;43078 -1;43105 -1;43174 -1;43250 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11131 B13056.71;26111 B13056.129;27968 B13056.76;29244 B13056.106;30071 B13056.77;33174 B13056.121;33677 B13056.78;34078 B13056.107;34473 B13056.79;29912 B13056.130;35728 B13056.84;37548 B13056.110;37700 B13056.85;40375 B13056.123;40477 B13056.86;40636 B13056.111;40714 B13056.87;33522 B13056.131;41146 B13056.92;41560 B13056.114;41664 B13056.93;42102 B13056.125;42237 B13056.94;42469 B13056.115;42589 B13056.95;36391 B13056.132;42342 B13056.100;42924 B13056.118;42974 B13056.101;43078 B13056.127;43105 B13056.102;43174 B13056.119;43250 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11128 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (180645) 33554432, degreeTerms% "11128 1;11130 -1;26141 -1;27978 -1;29255 -1;30092 -1;33183 -1;33696 -1;34084 -1;34483 -1;29912 -1;35728 -1;37548 -1;37700 -1;40375 -1;40477 -1;40636 -1;40714 -1;33559 -1;41167 -1;41569 -1;41674 -1;42108 -1;42244 -1;42479 -1;42600 -1;36391 -1;42342 -1;42924 -1;42974 -1;43078 -1;43105 -1;43174 -1;43250 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11130 B13056.71;26141 B13056.136;27978 B13056.80;29255 B13056.108;30092 B13056.81;33183 B13056.122;33696 B13056.82;34084 B13056.109;34483 B13056.83;29912 B13056.130;35728 B13056.84;37548 B13056.110;37700 B13056.85;40375 B13056.123;40477 B13056.86;40636 B13056.111;40714 B13056.87;33559 B13056.134;41167 B13056.135;41569 B13056.116;41674 B13056.97;42108 B13056.126;42244 B13056.98;42479 B13056.117;42600 B13056.99;36391 B13056.132;42342 B13056.100;42924 B13056.118;42974 B13056.101;43078 B13056.127;43105 B13056.102;43174 B13056.119;43250 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11128 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (15003) 1048576, degreeTerms% "11128 1;11129 -1;30488 -1;35055 -1;35280 -1;35507 -1;35709 -1;36176 -1;36272 -1;36474 -1;33522 -1;41146 -1;41560 -1;41664 -1;42102 -1;42237 -1;42469 -1;42589 -1;33559 -1;41167 -1;41569 -1;41674 -1;42108 -1;42244 -1;42479 -1;42600 -1;36391 -1;42342 -1;42924 -1;42974 -1;43078 -1;43105 -1;43174 -1;43250 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11129 B13056.71;30488 B13056.133;35055 B13056.88;35280 B13056.112;35507 B13056.89;35709 B13056.124;36176 B13056.90;36272 B13056.113;36474 B13056.91;33522 B13056.131;41146 B13056.92;41560 B13056.114;41664 B13056.93;42102 B13056.125;42237 B13056.94;42469 B13056.115;42589 B13056.95;33559 B13056.134;41167 B13056.135;41569 B13056.116;41674 B13056.97;42108 B13056.126;42244 B13056.98;42479 B13056.117;42600 B13056.99;36391 B13056.132;42342 B13056.100;42924 B13056.118;42974 B13056.101;43078 B13056.127;43105 B13056.102;43174 B13056.119;43250 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11135 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (52637) 2097152, degreeTerms% "11135 1;11141 -1;19270 -1;20699 -1;21202 -1;21425 -1;27970 -1;30072 -1;33678 -1;34474 -1;27983 -1;30094 -1;33698 -1;34485 -1;35730 -1;37701 -1;40478 -1;40716 -1;35069 -1;35516 -1;36195 -1;36485 -1;41144 -1;41666 -1;42238 -1;42591 -1;41170 -1;41677 -1;42246 -1;42603 -1;42336 -1;42979 -1;43109 -1;43251 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11141 B13056.71;19270 B13056.72;20699 B13056.73;21202 B13056.74;21425 B13056.75;27970 B13056.76;30072 B13056.77;33678 B13056.78;34474 B13056.79;27983 B13056.80;30094 B13056.81;33698 B13056.82;34485 B13056.83;35730 B13056.84;37701 B13056.85;40478 B13056.86;40716 B13056.87;35069 B13056.88;35516 B13056.89;36195 B13056.90;36485 B13056.91;41144 B13056.141;41666 B13056.93;42238 B13056.94;42591 B13056.95;41170 B13056.135;41677 B13056.97;42246 B13056.142;42603 B13056.99;42336 B13056.100;42979 B13056.101;43109 B13056.102;43251 B13056.103"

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

end EN.Certificate.ReplayDegreeRows.Rows13136
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13152

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11135 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-154265) 33554432, degreeTerms% "11135 1;11140 -1;19731 -1;20699 -1;21279 -1;21425 -1;29207 -1;30072 -1;34031 -1;34474 -1;29219 -1;30094 -1;34053 -1;34485 -1;37549 -1;37701 -1;40637 -1;40716 -1;35269 -1;35516 -1;36264 -1;36485 -1;41561 -1;41666 -1;42470 -1;42591 -1;41570 -1;41677 -1;42480 -1;42603 -1;42926 -1;42979 -1;43175 -1;43251 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11140 B13056.71;19731 B13056.104;20699 B13056.73;21279 B13056.105;21425 B13056.75;29207 B13056.106;30072 B13056.77;34031 B13056.107;34474 B13056.79;29219 B13056.108;30094 B13056.81;34053 B13056.109;34485 B13056.83;37549 B13056.110;37701 B13056.85;40637 B13056.111;40716 B13056.87;35269 B13056.112;35516 B13056.89;36264 B13056.113;36485 B13056.91;41561 B13056.114;41666 B13056.93;42470 B13056.115;42591 B13056.95;41570 B13056.116;41677 B13056.97;42480 B13056.117;42603 B13056.99;42926 B13056.118;42979 B13056.101;43175 B13056.119;43251 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11135 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-141877) 16777216, degreeTerms% "11135 1;11139 -1;20847 -1;21202 -1;21279 -1;21425 -1;33175 -1;33678 -1;34031 -1;34474 -1;33185 -1;33698 -1;34053 -1;34485 -1;40376 -1;40478 -1;40637 -1;40716 -1;35716 -1;36195 -1;36264 -1;36485 -1;42102 -1;42238 -1;42470 -1;42591 -1;42118 -1;42246 -1;42480 -1;42603 -1;43078 -1;43109 -1;43175 -1;43251 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11139 B13056.71;20847 B13056.120;21202 B13056.74;21279 B13056.105;21425 B13056.75;33175 B13056.121;33678 B13056.78;34031 B13056.107;34474 B13056.79;33185 B13056.122;33698 B13056.82;34053 B13056.109;34485 B13056.83;40376 B13056.123;40478 B13056.86;40637 B13056.111;40716 B13056.87;35716 B13056.124;36195 B13056.90;36264 B13056.113;36485 B13056.91;42102 B13056.144;42238 B13056.94;42470 B13056.115;42591 B13056.95;42118 B13056.126;42246 B13056.142;42480 B13056.117;42603 B13056.99;43078 B13056.140;43109 B13056.102;43175 B13056.119;43251 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11135 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (81235) 16777216, degreeTerms% "11135 1;11138 -1;26107 -1;27970 -1;29207 -1;30072 -1;33175 -1;33678 -1;34031 -1;34474 -1;29905 -1;35730 -1;37549 -1;37701 -1;40376 -1;40478 -1;40637 -1;40716 -1;33520 -1;41144 -1;41561 -1;41666 -1;42102 -1;42238 -1;42470 -1;42591 -1;36387 -1;42336 -1;42926 -1;42979 -1;43078 -1;43109 -1;43175 -1;43251 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11138 B13056.71;26107 B13056.129;27970 B13056.76;29207 B13056.106;30072 B13056.77;33175 B13056.121;33678 B13056.78;34031 B13056.107;34474 B13056.79;29905 B13056.130;35730 B13056.84;37549 B13056.110;37701 B13056.85;40376 B13056.123;40478 B13056.86;40637 B13056.111;40716 B13056.87;33520 B13056.131;41144 B13056.141;41561 B13056.114;41666 B13056.93;42102 B13056.144;42238 B13056.94;42470 B13056.115;42591 B13056.95;36387 B13056.132;42336 B13056.100;42926 B13056.118;42979 B13056.101;43078 B13056.140;43109 B13056.102;43175 B13056.119;43251 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11135 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-64459) 4194304, degreeTerms% "11135 1;11137 -1;26143 -1;27983 -1;29219 -1;30094 -1;33185 -1;33698 -1;34053 -1;34485 -1;29905 -1;35730 -1;37549 -1;37701 -1;40376 -1;40478 -1;40637 -1;40716 -1;33576 -1;41170 -1;41570 -1;41677 -1;42118 -1;42246 -1;42480 -1;42603 -1;36387 -1;42336 -1;42926 -1;42979 -1;43078 -1;43109 -1;43175 -1;43251 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11137 B13056.71;26143 B13056.136;27983 B13056.80;29219 B13056.108;30094 B13056.81;33185 B13056.122;33698 B13056.82;34053 B13056.109;34485 B13056.83;29905 B13056.130;35730 B13056.84;37549 B13056.110;37701 B13056.85;40376 B13056.123;40478 B13056.86;40637 B13056.111;40716 B13056.87;33576 B13056.134;41170 B13056.135;41570 B13056.116;41677 B13056.97;42118 B13056.126;42246 B13056.142;42480 B13056.117;42603 B13056.99;36387 B13056.132;42336 B13056.100;42926 B13056.118;42979 B13056.101;43078 B13056.140;43109 B13056.102;43175 B13056.119;43251 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11135 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (213691) 8388608, degreeTerms% "11135 1;11136 -1;30505 -1;35069 -1;35269 -1;35516 -1;35716 -1;36195 -1;36264 -1;36485 -1;33520 -1;41144 -1;41561 -1;41666 -1;42102 -1;42238 -1;42470 -1;42591 -1;33576 -1;41170 -1;41570 -1;41677 -1;42118 -1;42246 -1;42480 -1;42603 -1;36387 -1;42336 -1;42926 -1;42979 -1;43078 -1;43109 -1;43175 -1;43251 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11136 B13056.71;30505 B13056.133;35069 B13056.88;35269 B13056.112;35516 B13056.89;35716 B13056.124;36195 B13056.90;36264 B13056.113;36485 B13056.91;33520 B13056.131;41144 B13056.141;41561 B13056.114;41666 B13056.93;42102 B13056.144;42238 B13056.94;42470 B13056.115;42591 B13056.95;33576 B13056.134;41170 B13056.135;41570 B13056.116;41677 B13056.97;42118 B13056.126;42246 B13056.142;42480 B13056.117;42603 B13056.99;36387 B13056.132;42336 B13056.100;42926 B13056.118;42979 B13056.101;43078 B13056.140;43109 B13056.102;43175 B13056.119;43251 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11142 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (57813) 33554432, degreeTerms% "11142 1;11148 -1;19271 -1;20700 -1;21203 -1;21426 -1;27973 -1;30073 -1;33679 -1;34476 -1;27980 -1;30093 -1;33697 -1;34484 -1;35732 -1;37702 -1;40479 -1;40717 -1;35070 -1;35517 -1;36196 -1;36486 -1;41148 -1;41667 -1;42239 -1;42592 -1;41152 -1;41676 -1;42245 -1;42602 -1;42340 -1;42980 -1;43110 -1;43252 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11148 B13056.71;19271 B13056.72;20700 B13056.73;21203 B13056.74;21426 B13056.75;27973 B13056.76;30073 B13056.77;33679 B13056.78;34476 B13056.79;27980 B13056.80;30093 B13056.81;33697 B13056.82;34484 B13056.83;35732 B13056.84;37702 B13056.85;40479 B13056.86;40717 B13056.87;35070 B13056.88;35517 B13056.89;36196 B13056.90;36486 B13056.91;41148 B13056.141;41667 B13056.93;42239 B13056.143;42592 B13056.95;41152 B13056.135;41676 B13056.97;42245 B13056.142;42602 B13056.99;42340 B13056.100;42980 B13056.101;43110 B13056.102;43252 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11142 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1798373) 67108864, degreeTerms% "11142 1;11147 -1;19732 -1;20700 -1;21280 -1;21426 -1;29217 -1;30073 -1;34052 -1;34476 -1;29209 -1;30093 -1;34032 -1;34484 -1;37550 -1;37702 -1;40638 -1;40717 -1;35270 -1;35517 -1;36265 -1;36486 -1;41562 -1;41667 -1;42471 -1;42592 -1;41563 -1;41676 -1;42472 -1;42602 -1;42927 -1;42980 -1;43176 -1;43252 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11147 B13056.71;19732 B13056.145;20700 B13056.73;21280 B13056.146;21426 B13056.75;29217 B13056.106;30073 B13056.77;34052 B13056.107;34476 B13056.79;29209 B13056.108;30093 B13056.81;34032 B13056.109;34484 B13056.83;37550 B13056.110;37702 B13056.85;40638 B13056.111;40717 B13056.87;35270 B13056.147;35517 B13056.89;36265 B13056.148;36486 B13056.91;41562 B13056.114;41667 B13056.93;42471 B13056.115;42592 B13056.95;41563 B13056.149;41676 B13056.97;42472 B13056.150;42602 B13056.99;42927 B13056.118;42980 B13056.101;43176 B13056.119;43252 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11142 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2434215) 67108864, degreeTerms% "11142 1;11146 -1;20848 -1;21203 -1;21280 -1;21426 -1;33176 -1;33679 -1;34052 -1;34476 -1;33184 -1;33697 -1;34032 -1;34484 -1;40377 -1;40479 -1;40638 -1;40717 -1;35717 -1;36196 -1;36265 -1;36486 -1;42105 -1;42239 -1;42471 -1;42592 -1;42114 -1;42245 -1;42472 -1;42602 -1;43080 -1;43110 -1;43176 -1;43252 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11146 B13056.71;20848 B13056.120;21203 B13056.74;21280 B13056.146;21426 B13056.75;33176 B13056.121;33679 B13056.78;34052 B13056.107;34476 B13056.79;33184 B13056.122;33697 B13056.82;34032 B13056.109;34484 B13056.83;40377 B13056.123;40479 B13056.86;40638 B13056.111;40717 B13056.87;35717 B13056.124;36196 B13056.90;36265 B13056.148;36486 B13056.91;42105 B13056.125;42239 B13056.143;42471 B13056.115;42592 B13056.95;42114 B13056.151;42245 B13056.142;42472 B13056.150;42602 B13056.99;43080 B13056.140;43110 B13056.102;43176 B13056.119;43252 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11142 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-583041) 33554432, degreeTerms% "11142 1;11145 -1;26113 -1;27973 -1;29217 -1;30073 -1;33176 -1;33679 -1;34052 -1;34476 -1;29909 -1;35732 -1;37550 -1;37702 -1;40377 -1;40479 -1;40638 -1;40717 -1;33527 -1;41148 -1;41562 -1;41667 -1;42105 -1;42239 -1;42471 -1;42592 -1;36390 -1;42340 -1;42927 -1;42980 -1;43080 -1;43110 -1;43176 -1;43252 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11145 B13056.71;26113 B13056.129;27973 B13056.76;29217 B13056.106;30073 B13056.77;33176 B13056.121;33679 B13056.78;34052 B13056.107;34476 B13056.79;29909 B13056.130;35732 B13056.84;37550 B13056.110;37702 B13056.85;40377 B13056.123;40479 B13056.86;40638 B13056.111;40717 B13056.87;33527 B13056.131;41148 B13056.141;41562 B13056.114;41667 B13056.93;42105 B13056.125;42239 B13056.143;42471 B13056.115;42592 B13056.95;36390 B13056.132;42340 B13056.100;42927 B13056.118;42980 B13056.101;43080 B13056.140;43110 B13056.102;43176 B13056.119;43252 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11142 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (2106973) 67108864, degreeTerms% "11142 1;11144 -1;26119 -1;27980 -1;29209 -1;30093 -1;33184 -1;33697 -1;34032 -1;34484 -1;29909 -1;35732 -1;37550 -1;37702 -1;40377 -1;40479 -1;40638 -1;40717 -1;33544 -1;41152 -1;41563 -1;41676 -1;42114 -1;42245 -1;42472 -1;42602 -1;36390 -1;42340 -1;42927 -1;42980 -1;43080 -1;43110 -1;43176 -1;43252 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11144 B13056.71;26119 B13056.136;27980 B13056.80;29209 B13056.108;30093 B13056.81;33184 B13056.122;33697 B13056.82;34032 B13056.109;34484 B13056.83;29909 B13056.130;35732 B13056.84;37550 B13056.110;37702 B13056.85;40377 B13056.123;40479 B13056.86;40638 B13056.111;40717 B13056.87;33544 B13056.134;41152 B13056.135;41563 B13056.149;41676 B13056.97;42114 B13056.151;42245 B13056.142;42472 B13056.150;42602 B13056.99;36390 B13056.132;42340 B13056.100;42927 B13056.118;42980 B13056.101;43080 B13056.140;43110 B13056.102;43176 B13056.119;43252 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11142 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-76965) 4194304, degreeTerms% "11142 1;11143 -1;30508 -1;35070 -1;35270 -1;35517 -1;35717 -1;36196 -1;36265 -1;36486 -1;33527 -1;41148 -1;41562 -1;41667 -1;42105 -1;42239 -1;42471 -1;42592 -1;33544 -1;41152 -1;41563 -1;41676 -1;42114 -1;42245 -1;42472 -1;42602 -1;36390 -1;42340 -1;42927 -1;42980 -1;43080 -1;43110 -1;43176 -1;43252 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11143 B13056.71;30508 B13056.133;35070 B13056.88;35270 B13056.147;35517 B13056.89;35717 B13056.124;36196 B13056.90;36265 B13056.148;36486 B13056.91;33527 B13056.131;41148 B13056.141;41562 B13056.114;41667 B13056.93;42105 B13056.125;42239 B13056.143;42471 B13056.115;42592 B13056.95;33544 B13056.134;41152 B13056.135;41563 B13056.149;41676 B13056.97;42114 B13056.151;42245 B13056.142;42472 B13056.150;42602 B13056.99;36390 B13056.132;42340 B13056.100;42927 B13056.118;42980 B13056.101;43080 B13056.140;43110 B13056.102;43176 B13056.119;43252 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11149 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1504691) 67108864, degreeTerms% "11149 1;11155 -1;19272 -1;20701 -1;21204 -1;21427 -1;27974 -1;30075 -1;33680 -1;34477 -1;27984 -1;30096 -1;33699 -1;34486 -1;35734 -1;37704 -1;40480 -1;40718 -1;35068 -1;35515 -1;36194 -1;36484 -1;41148 -1;41668 -1;42239 -1;42593 -1;41172 -1;41678 -1;42247 -1;42604 -1;42346 -1;42981 -1;43111 -1;43253 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11155 B13056.71;19272 B13056.72;20701 B13056.73;21204 B13056.74;21427 B13056.75;27974 B13056.76;30075 B13056.77;33680 B13056.78;34477 B13056.79;27984 B13056.80;30096 B13056.81;33699 B13056.82;34486 B13056.83;35734 B13056.84;37704 B13056.85;40480 B13056.86;40718 B13056.87;35068 B13056.88;35515 B13056.89;36194 B13056.90;36484 B13056.91;41148 B13056.92;41668 B13056.93;42239 B13056.94;42593 B13056.95;41172 B13056.135;41678 B13056.97;42247 B13056.142;42604 B13056.99;42346 B13056.100;42981 B13056.101;43111 B13056.102;43253 B13056.103"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11149 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (864575) 33554432, degreeTerms% "11149 1;11154 -1;19739 -1;20701 -1;21287 -1;21427 -1;29234 -1;30075 -1;34061 -1;34477 -1;29236 -1;30096 -1;34062 -1;34486 -1;37552 -1;37704 -1;40639 -1;40718 -1;35255 -1;35515 -1;36258 -1;36484 -1;41563 -1;41668 -1;42472 -1;42593 -1;41571 -1;41678 -1;42481 -1;42604 -1;42928 -1;42981 -1;43177 -1;43253 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11154 B13056.71;19739 B13056.104;20701 B13056.73;21287 B13056.138;21427 B13056.75;29234 B13056.106;30075 B13056.77;34061 B13056.107;34477 B13056.79;29236 B13056.108;30096 B13056.81;34062 B13056.109;34486 B13056.83;37552 B13056.110;37704 B13056.85;40639 B13056.111;40718 B13056.87;35255 B13056.112;35515 B13056.89;36258 B13056.139;36484 B13056.91;41563 B13056.114;41668 B13056.93;42472 B13056.115;42593 B13056.95;41571 B13056.116;41678 B13056.97;42481 B13056.117;42604 B13056.99;42928 B13056.118;42981 B13056.101;43177 B13056.119;43253 B13056.103"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11149 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-560967) 33554432, degreeTerms% "11149 1;11153 -1;20849 -1;21204 -1;21287 -1;21427 -1;33177 -1;33680 -1;34061 -1;34477 -1;33186 -1;33699 -1;34062 -1;34486 -1;40378 -1;40480 -1;40639 -1;40718 -1;35715 -1;36194 -1;36258 -1;36484 -1;42104 -1;42239 -1;42472 -1;42593 -1;42117 -1;42247 -1;42481 -1;42604 -1;43081 -1;43111 -1;43177 -1;43253 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11153 B13056.71;20849 B13056.120;21204 B13056.74;21287 B13056.138;21427 B13056.75;33177 B13056.121;33680 B13056.78;34061 B13056.107;34477 B13056.79;33186 B13056.122;33699 B13056.82;34062 B13056.109;34486 B13056.83;40378 B13056.123;40480 B13056.86;40639 B13056.111;40718 B13056.87;35715 B13056.124;36194 B13056.90;36258 B13056.139;36484 B13056.91;42104 B13056.125;42239 B13056.94;42472 B13056.115;42593 B13056.95;42117 B13056.126;42247 B13056.142;42481 B13056.117;42604 B13056.99;43081 B13056.140;43111 B13056.102;43177 B13056.119;43253 B13056.103"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11149 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (30011) 16777216, degreeTerms% "11149 1;11152 -1;26115 -1;27974 -1;29234 -1;30075 -1;33177 -1;33680 -1;34061 -1;34477 -1;29914 -1;35734 -1;37552 -1;37704 -1;40378 -1;40480 -1;40639 -1;40718 -1;33523 -1;41148 -1;41563 -1;41668 -1;42104 -1;42239 -1;42472 -1;42593 -1;36392 -1;42346 -1;42928 -1;42981 -1;43081 -1;43111 -1;43177 -1;43253 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11152 B13056.71;26115 B13056.129;27974 B13056.76;29234 B13056.106;30075 B13056.77;33177 B13056.121;33680 B13056.78;34061 B13056.107;34477 B13056.79;29914 B13056.130;35734 B13056.84;37552 B13056.110;37704 B13056.85;40378 B13056.123;40480 B13056.86;40639 B13056.111;40718 B13056.87;33523 B13056.131;41148 B13056.92;41563 B13056.114;41668 B13056.93;42104 B13056.125;42239 B13056.94;42472 B13056.115;42593 B13056.95;36392 B13056.132;42346 B13056.100;42928 B13056.118;42981 B13056.101;43081 B13056.140;43111 B13056.102;43177 B13056.119;43253 B13056.103"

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

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11149 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-154953) 33554432, degreeTerms% "11149 1;11151 -1;26145 -1;27984 -1;29236 -1;30096 -1;33186 -1;33699 -1;34062 -1;34486 -1;29914 -1;35734 -1;37552 -1;37704 -1;40378 -1;40480 -1;40639 -1;40718 -1;33565 -1;41172 -1;41571 -1;41678 -1;42117 -1;42247 -1;42481 -1;42604 -1;36392 -1;42346 -1;42928 -1;42981 -1;43081 -1;43111 -1;43177 -1;43253 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11151 B13056.71;26145 B13056.136;27984 B13056.80;29236 B13056.108;30096 B13056.81;33186 B13056.122;33699 B13056.82;34062 B13056.109;34486 B13056.83;29914 B13056.130;35734 B13056.84;37552 B13056.110;37704 B13056.85;40378 B13056.123;40480 B13056.86;40639 B13056.111;40718 B13056.87;33565 B13056.134;41172 B13056.135;41571 B13056.116;41678 B13056.97;42117 B13056.126;42247 B13056.142;42481 B13056.117;42604 B13056.99;36392 B13056.132;42346 B13056.100;42928 B13056.118;42981 B13056.101;43081 B13056.140;43111 B13056.102;43177 B13056.119;43253 B13056.103"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13152
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13168

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11149 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-400587) 67108864, degreeTerms% "11149 1;11150 -1;30494 -1;35068 -1;35255 -1;35515 -1;35715 -1;36194 -1;36258 -1;36484 -1;33523 -1;41148 -1;41563 -1;41668 -1;42104 -1;42239 -1;42472 -1;42593 -1;33565 -1;41172 -1;41571 -1;41678 -1;42117 -1;42247 -1;42481 -1;42604 -1;36392 -1;42346 -1;42928 -1;42981 -1;43081 -1;43111 -1;43177 -1;43253 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11150 B13056.71;30494 B13056.133;35068 B13056.88;35255 B13056.112;35515 B13056.89;35715 B13056.124;36194 B13056.90;36258 B13056.139;36484 B13056.91;33523 B13056.131;41148 B13056.92;41563 B13056.114;41668 B13056.93;42104 B13056.125;42239 B13056.94;42472 B13056.115;42593 B13056.95;33565 B13056.134;41172 B13056.135;41571 B13056.116;41678 B13056.97;42117 B13056.126;42247 B13056.142;42481 B13056.117;42604 B13056.99;36392 B13056.132;42346 B13056.100;42928 B13056.118;42981 B13056.101;43081 B13056.140;43111 B13056.102;43177 B13056.119;43253 B13056.103"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11156 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-283243) 33554432, degreeTerms% "11156 1;11162 -1;19273 -1;20702 -1;21199 -1;21428 -1;27971 -1;30076 -1;33681 -1;34478 -1;27985 -1;30099 -1;33702 -1;34488 -1;35731 -1;37706 -1;40482 -1;40722 -1;35071 -1;35518 -1;36192 -1;36488 -1;41145 -1;41671 -1;42241 -1;42597 -1;41171 -1;41682 -1;42252 -1;42609 -1;42337 -1;42982 -1;43112 -1;43254 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11162 B13056.71;19273 B13056.72;20702 B13056.73;21199 B13056.74;21428 B13056.75;27971 B13056.76;30076 B13056.77;33681 B13056.78;34478 B13056.79;27985 B13056.80;30099 B13056.81;33702 B13056.82;34488 B13056.83;35731 B13056.84;37706 B13056.85;40482 B13056.86;40722 B13056.87;35071 B13056.88;35518 B13056.89;36192 B13056.90;36488 B13056.91;41145 B13056.92;41671 B13056.93;42241 B13056.94;42597 B13056.95;41171 B13056.135;41682 B13056.97;42252 B13056.142;42609 B13056.99;42337 B13056.100;42982 B13056.101;43112 B13056.102;43254 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11156 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-717405) 33554432, degreeTerms% "11156 1;11161 -1;19754 -1;20702 -1;21295 -1;21428 -1;29245 -1;30076 -1;34079 -1;34478 -1;29258 -1;30099 -1;34087 -1;34488 -1;37554 -1;37706 -1;40643 -1;40722 -1;35285 -1;35518 -1;36278 -1;36488 -1;41566 -1;41671 -1;42476 -1;42597 -1;41575 -1;41682 -1;42486 -1;42609 -1;42929 -1;42982 -1;43178 -1;43254 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11161 B13056.71;19754 B13056.104;20702 B13056.73;21295 B13056.105;21428 B13056.75;29245 B13056.106;30076 B13056.77;34079 B13056.107;34478 B13056.79;29258 B13056.108;30099 B13056.81;34087 B13056.109;34488 B13056.83;37554 B13056.110;37706 B13056.85;40643 B13056.111;40722 B13056.87;35285 B13056.112;35518 B13056.89;36278 B13056.113;36488 B13056.91;41566 B13056.114;41671 B13056.93;42476 B13056.115;42597 B13056.95;41575 B13056.116;41682 B13056.97;42486 B13056.117;42609 B13056.99;42929 B13056.118;42982 B13056.101;43178 B13056.119;43254 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11156 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1344007) 67108864, degreeTerms% "11156 1;11160 -1;20833 -1;21199 -1;21295 -1;21428 -1;33178 -1;33681 -1;34079 -1;34478 -1;33189 -1;33702 -1;34087 -1;34488 -1;40380 -1;40482 -1;40643 -1;40722 -1;35702 -1;36192 -1;36278 -1;36488 -1;42090 -1;42241 -1;42476 -1;42597 -1;42120 -1;42252 -1;42486 -1;42609 -1;43068 -1;43112 -1;43178 -1;43254 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11160 B13056.71;20833 B13056.120;21199 B13056.74;21295 B13056.105;21428 B13056.75;33178 B13056.121;33681 B13056.78;34079 B13056.107;34478 B13056.79;33189 B13056.122;33702 B13056.82;34087 B13056.109;34488 B13056.83;40380 B13056.123;40482 B13056.86;40643 B13056.111;40722 B13056.87;35702 B13056.124;36192 B13056.90;36278 B13056.113;36488 B13056.91;42090 B13056.144;42241 B13056.94;42476 B13056.115;42597 B13056.95;42120 B13056.126;42252 B13056.142;42486 B13056.117;42609 B13056.99;43068 B13056.140;43112 B13056.102;43178 B13056.119;43254 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11156 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (920863) 67108864, degreeTerms% "11156 1;11159 -1;26108 -1;27971 -1;29245 -1;30076 -1;33178 -1;33681 -1;34079 -1;34478 -1;29906 -1;35731 -1;37554 -1;37706 -1;40380 -1;40482 -1;40643 -1;40722 -1;33519 -1;41145 -1;41566 -1;41671 -1;42090 -1;42241 -1;42476 -1;42597 -1;36386 -1;42337 -1;42929 -1;42982 -1;43068 -1;43112 -1;43178 -1;43254 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11159 B13056.71;26108 B13056.129;27971 B13056.76;29245 B13056.106;30076 B13056.77;33178 B13056.121;33681 B13056.78;34079 B13056.107;34478 B13056.79;29906 B13056.130;35731 B13056.84;37554 B13056.110;37706 B13056.85;40380 B13056.123;40482 B13056.86;40643 B13056.111;40722 B13056.87;33519 B13056.131;41145 B13056.92;41566 B13056.114;41671 B13056.93;42090 B13056.144;42241 B13056.94;42476 B13056.115;42597 B13056.95;36386 B13056.132;42337 B13056.100;42929 B13056.118;42982 B13056.101;43068 B13056.140;43112 B13056.102;43178 B13056.119;43254 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11156 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (424765) 16777216, degreeTerms% "11156 1;11158 -1;26144 -1;27985 -1;29258 -1;30099 -1;33189 -1;33702 -1;34087 -1;34488 -1;29906 -1;35731 -1;37554 -1;37706 -1;40380 -1;40482 -1;40643 -1;40722 -1;33575 -1;41171 -1;41575 -1;41682 -1;42120 -1;42252 -1;42486 -1;42609 -1;36386 -1;42337 -1;42929 -1;42982 -1;43068 -1;43112 -1;43178 -1;43254 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11158 B13056.71;26144 B13056.136;27985 B13056.80;29258 B13056.108;30099 B13056.81;33189 B13056.122;33702 B13056.82;34087 B13056.109;34488 B13056.83;29906 B13056.130;35731 B13056.84;37554 B13056.110;37706 B13056.85;40380 B13056.123;40482 B13056.86;40643 B13056.111;40722 B13056.87;33575 B13056.134;41171 B13056.135;41575 B13056.116;41682 B13056.97;42120 B13056.126;42252 B13056.142;42486 B13056.117;42609 B13056.99;36386 B13056.132;42337 B13056.100;42929 B13056.118;42982 B13056.101;43068 B13056.140;43112 B13056.102;43178 B13056.119;43254 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11156 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-4370689) 67108864, degreeTerms% "11156 1;11157 -1;30504 -1;35071 -1;35285 -1;35518 -1;35702 -1;36192 -1;36278 -1;36488 -1;33519 -1;41145 -1;41566 -1;41671 -1;42090 -1;42241 -1;42476 -1;42597 -1;33575 -1;41171 -1;41575 -1;41682 -1;42120 -1;42252 -1;42486 -1;42609 -1;36386 -1;42337 -1;42929 -1;42982 -1;43068 -1;43112 -1;43178 -1;43254 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11157 B13056.71;30504 B13056.133;35071 B13056.88;35285 B13056.112;35518 B13056.89;35702 B13056.124;36192 B13056.90;36278 B13056.113;36488 B13056.91;33519 B13056.131;41145 B13056.92;41566 B13056.114;41671 B13056.93;42090 B13056.144;42241 B13056.94;42476 B13056.115;42597 B13056.95;33575 B13056.134;41171 B13056.135;41575 B13056.116;41682 B13056.97;42120 B13056.126;42252 B13056.142;42486 B13056.117;42609 B13056.99;36386 B13056.132;42337 B13056.100;42929 B13056.118;42982 B13056.101;43068 B13056.140;43112 B13056.102;43178 B13056.119;43254 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11163 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2562503) 67108864, degreeTerms% "11163 1;11169 -1;19274 -1;20703 -1;21200 -1;21429 -1;27975 -1;30078 -1;33683 -1;34480 -1;27981 -1;30097 -1;33700 -1;34487 -1;35733 -1;37708 -1;40483 -1;40723 -1;35072 -1;35519 -1;36193 -1;36489 -1;41149 -1;41672 -1;42242 -1;42598 -1;41159 -1;41681 -1;42251 -1;42608 -1;42341 -1;42983 -1;43113 -1;43255 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11169 B13056.71;19274 B13056.72;20703 B13056.73;21200 B13056.74;21429 B13056.75;27975 B13056.76;30078 B13056.77;33683 B13056.78;34480 B13056.79;27981 B13056.80;30097 B13056.81;33700 B13056.82;34487 B13056.83;35733 B13056.84;37708 B13056.85;40483 B13056.86;40723 B13056.87;35072 B13056.88;35519 B13056.89;36193 B13056.90;36489 B13056.91;41149 B13056.141;41672 B13056.93;42242 B13056.94;42598 B13056.95;41159 B13056.96;41681 B13056.97;42251 B13056.142;42608 B13056.99;42341 B13056.100;42983 B13056.101;43113 B13056.102;43255 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11163 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1234611) 33554432, degreeTerms% "11163 1;11168 -1;19755 -1;20703 -1;21296 -1;21429 -1;29247 -1;30078 -1;34081 -1;34480 -1;29256 -1;30097 -1;34085 -1;34487 -1;37556 -1;37708 -1;40644 -1;40723 -1;35286 -1;35519 -1;36279 -1;36489 -1;41567 -1;41672 -1;42477 -1;42598 -1;41574 -1;41681 -1;42485 -1;42608 -1;42930 -1;42983 -1;43179 -1;43255 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11168 B13056.71;19755 B13056.104;20703 B13056.73;21296 B13056.105;21429 B13056.75;29247 B13056.106;30078 B13056.77;34081 B13056.107;34480 B13056.79;29256 B13056.108;30097 B13056.81;34085 B13056.109;34487 B13056.83;37556 B13056.110;37708 B13056.85;40644 B13056.111;40723 B13056.87;35286 B13056.112;35519 B13056.89;36279 B13056.113;36489 B13056.91;41567 B13056.114;41672 B13056.93;42477 B13056.115;42598 B13056.95;41574 B13056.116;41681 B13056.97;42485 B13056.117;42608 B13056.99;42930 B13056.118;42983 B13056.101;43179 B13056.119;43255 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11163 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (7657) 16777216, degreeTerms% "11163 1;11167 -1;20834 -1;21200 -1;21296 -1;21429 -1;33180 -1;33683 -1;34081 -1;34480 -1;33187 -1;33700 -1;34085 -1;34487 -1;40381 -1;40483 -1;40644 -1;40723 -1;35703 -1;36193 -1;36279 -1;36489 -1;42106 -1;42242 -1;42477 -1;42598 -1;42099 -1;42251 -1;42485 -1;42608 -1;43071 -1;43113 -1;43179 -1;43255 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11167 B13056.71;20834 B13056.152;21200 B13056.74;21296 B13056.105;21429 B13056.75;33180 B13056.121;33683 B13056.78;34081 B13056.107;34480 B13056.79;33187 B13056.122;33700 B13056.82;34085 B13056.109;34487 B13056.83;40381 B13056.123;40483 B13056.86;40644 B13056.111;40723 B13056.87;35703 B13056.153;36193 B13056.90;36279 B13056.113;36489 B13056.91;42106 B13056.144;42242 B13056.94;42477 B13056.115;42598 B13056.95;42099 B13056.151;42251 B13056.142;42485 B13056.117;42608 B13056.99;43071 B13056.154;43113 B13056.102;43179 B13056.119;43255 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11163 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (617455) 67108864, degreeTerms% "11163 1;11166 -1;26114 -1;27975 -1;29247 -1;30078 -1;33180 -1;33683 -1;34081 -1;34480 -1;29910 -1;35733 -1;37556 -1;37708 -1;40381 -1;40483 -1;40644 -1;40723 -1;33526 -1;41149 -1;41567 -1;41672 -1;42106 -1;42242 -1;42477 -1;42598 -1;36389 -1;42341 -1;42930 -1;42983 -1;43071 -1;43113 -1;43179 -1;43255 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11166 B13056.71;26114 B13056.129;27975 B13056.76;29247 B13056.106;30078 B13056.77;33180 B13056.121;33683 B13056.78;34081 B13056.107;34480 B13056.79;29910 B13056.130;35733 B13056.84;37556 B13056.110;37708 B13056.85;40381 B13056.123;40483 B13056.86;40644 B13056.111;40723 B13056.87;33526 B13056.131;41149 B13056.141;41567 B13056.114;41672 B13056.93;42106 B13056.144;42242 B13056.94;42477 B13056.115;42598 B13056.95;36389 B13056.132;42341 B13056.100;42930 B13056.118;42983 B13056.101;43071 B13056.154;43113 B13056.102;43179 B13056.119;43255 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11163 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (1972207) 67108864, degreeTerms% "11163 1;11165 -1;26127 -1;27981 -1;29256 -1;30097 -1;33187 -1;33700 -1;34085 -1;34487 -1;29910 -1;35733 -1;37556 -1;37708 -1;40381 -1;40483 -1;40644 -1;40723 -1;33535 -1;41159 -1;41574 -1;41681 -1;42099 -1;42251 -1;42485 -1;42608 -1;36389 -1;42341 -1;42930 -1;42983 -1;43071 -1;43113 -1;43179 -1;43255 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11165 B13056.71;26127 B13056.136;27981 B13056.80;29256 B13056.108;30097 B13056.81;33187 B13056.122;33700 B13056.82;34085 B13056.109;34487 B13056.83;29910 B13056.130;35733 B13056.84;37556 B13056.110;37708 B13056.85;40381 B13056.123;40483 B13056.86;40644 B13056.111;40723 B13056.87;33535 B13056.134;41159 B13056.96;41574 B13056.116;41681 B13056.97;42099 B13056.151;42251 B13056.142;42485 B13056.117;42608 B13056.99;36389 B13056.132;42341 B13056.100;42930 B13056.118;42983 B13056.101;43071 B13056.154;43113 B13056.102;43179 B13056.119;43255 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11163 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1653213) 67108864, degreeTerms% "11163 1;11164 -1;30507 -1;35072 -1;35286 -1;35519 -1;35703 -1;36193 -1;36279 -1;36489 -1;33526 -1;41149 -1;41567 -1;41672 -1;42106 -1;42242 -1;42477 -1;42598 -1;33535 -1;41159 -1;41574 -1;41681 -1;42099 -1;42251 -1;42485 -1;42608 -1;36389 -1;42341 -1;42930 -1;42983 -1;43071 -1;43113 -1;43179 -1;43255 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11164 B13056.71;30507 B13056.133;35072 B13056.88;35286 B13056.112;35519 B13056.89;35703 B13056.153;36193 B13056.90;36279 B13056.113;36489 B13056.91;33526 B13056.131;41149 B13056.141;41567 B13056.114;41672 B13056.93;42106 B13056.144;42242 B13056.94;42477 B13056.115;42598 B13056.95;33535 B13056.134;41159 B13056.96;41574 B13056.116;41681 B13056.97;42099 B13056.151;42251 B13056.142;42485 B13056.117;42608 B13056.99;36389 B13056.132;42341 B13056.100;42930 B13056.118;42983 B13056.101;43071 B13056.154;43113 B13056.102;43179 B13056.119;43255 B13056.103"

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
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11170 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (3991349) 67108864, degreeTerms% "11170 1;11175 -1;19275 -1;20704 -1;21205 -1;21430 -1;27995 -2;30109 -2;33704 -2;34490 -2;35735 -1;37724 -1;40484 -1;40724 -1;35053 -1;35505 -1;36174 -1;36473 -1;41166 -2;41683 -2;42243 -2;42610 -2;42374 -1;42984 -1;43114 -1;43256 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11175 B13056.71;19275 B13056.72;20704 B13056.73;21205 B13056.74;21430 B13056.75;27995 B13056.76;30109 B13056.77;33704 B13056.78;34490 B13056.79;27995 B13056.80;30109 B13056.81;33704 B13056.82;34490 B13056.83;35735 B13056.84;37724 B13056.85;40484 B13056.86;40724 B13056.87;35053 B13056.88;35505 B13056.89;36174 B13056.90;36473 B13056.91;41166 B13056.92;41683 B13056.93;42243 B13056.94;42610 B13056.95;41166 B13056.96;41683 B13056.97;42243 B13056.98;42610 B13056.99;42374 B13056.100;42984 B13056.101;43114 B13056.102;43256 B13056.103"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11170 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2154239) 67108864, degreeTerms% "11170 1;11174 -1;19756 -1;20704 -1;21298 -1;21430 -1;29259 -2;30109 -2;34089 -2;34490 -2;37563 -1;37724 -1;40645 -1;40724 -1;35279 -1;35505 -1;36271 -1;36473 -1;41576 -2;41683 -2;42487 -2;42610 -2;42931 -1;42984 -1;43180 -1;43256 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11174 B13056.71;19756 B13056.104;20704 B13056.73;21298 B13056.105;21430 B13056.75;29259 B13056.106;30109 B13056.77;34089 B13056.107;34490 B13056.79;29259 B13056.108;30109 B13056.81;34089 B13056.109;34490 B13056.83;37563 B13056.110;37724 B13056.85;40645 B13056.111;40724 B13056.87;35279 B13056.112;35505 B13056.89;36271 B13056.113;36473 B13056.91;41576 B13056.114;41683 B13056.93;42487 B13056.115;42610 B13056.95;41576 B13056.116;41683 B13056.97;42487 B13056.117;42610 B13056.99;42931 B13056.118;42984 B13056.101;43180 B13056.119;43256 B13056.103"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11170 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-923625) 67108864, degreeTerms% "11170 1;11173 -1;20850 -1;21205 -1;21298 -1;21430 -1;33191 -2;33704 -2;34089 -2;34490 -2;40384 -1;40484 -1;40645 -1;40724 -1;35708 -1;36174 -1;36271 -1;36473 -1;42107 -2;42243 -2;42487 -2;42610 -2;43082 -1;43114 -1;43180 -1;43256 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11173 B13056.71;20850 B13056.120;21205 B13056.74;21298 B13056.105;21430 B13056.75;33191 B13056.121;33704 B13056.78;34089 B13056.107;34490 B13056.79;33191 B13056.122;33704 B13056.82;34089 B13056.109;34490 B13056.83;40384 B13056.123;40484 B13056.86;40645 B13056.111;40724 B13056.87;35708 B13056.124;36174 B13056.90;36271 B13056.113;36473 B13056.91;42107 B13056.125;42243 B13056.94;42487 B13056.115;42610 B13056.95;42107 B13056.126;42243 B13056.98;42487 B13056.117;42610 B13056.99;43082 B13056.127;43114 B13056.102;43180 B13056.119;43256 B13056.103"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13168
end
