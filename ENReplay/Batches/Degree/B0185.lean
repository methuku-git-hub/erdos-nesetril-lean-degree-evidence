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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows11712
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883
public import ENReplay.Keys.P018
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P052
public import ENReplay.Keys.P054
public import ENReplay.Keys.P057
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P067
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884
public import ENReplay.Keys.P053
public import ENReplay.Keys.P055

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows11840

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09706 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-176643) 33554432, degreeTerms% "09706 1;09709 -1;24212 -1;25008 -1;28287 -1;28633 -1;28308 -1;28648 -1;31365 -1;31507 -1;32587 -1;35074 -1;37230 -1;37373 -1;38325 -1;38428 -1;38929 -1;39095 -1;32597 -1;35078 -1;38343 -1;38440 -1;37248 -1;37391 -1;38952 -1;39120 -1;41125 -1;41180 -1;41254 -1;41345 -1;41261 -1;41352 -1;41398 -1;41455 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09709 B11712.83;24212 B11712.140;25008 B11712.88;28287 B11712.151;28633 B11712.89;28308 B11712.133;28648 B11712.90;31365 B11712.119;31507 B11712.91;32587 B11712.141;35074 B11712.96;37230 B11712.152;37373 B11712.97;38325 B11712.135;38428 B11712.98;38929 B11712.153;39095 B11712.99;32597 B11712.142;35078 B11712.104;38343 B11712.126;38440 B11712.105;37248 B11712.150;37391 B11712.106;38952 B11712.164;39120 B11712.107;41125 B11712.154;41180 B11712.112;41254 B11712.130;41345 B11712.113;41261 B11712.139;41352 B11712.114;41398 B11712.131;41455 B11712.115"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09706 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-641955) 16777216, degreeTerms% "09706 1;09708 -1;25768 -1;27595 -1;27309 -1;29158 -1;28357 -1;31659 -1;29233 -1;31792 -1;32587 -1;35074 -1;37230 -1;37373 -1;38325 -1;38428 -1;38929 -1;39095 -1;37051 -1;38816 -1;37280 -1;38987 -1;37301 -1;39011 -1;37563 -1;39844 -1;41125 -1;41180 -1;41254 -1;41345 -1;41261 -1;41352 -1;41398 -1;41455 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09708 B11712.83;25768 B11712.144;27595 B11712.92;27309 B11712.149;29158 B11712.93;28357 B11712.134;31659 B11712.94;29233 B11712.121;31792 B11712.95;32587 B11712.141;35074 B11712.96;37230 B11712.152;37373 B11712.97;38325 B11712.135;38428 B11712.98;38929 B11712.153;39095 B11712.99;37051 B11712.145;38816 B11712.108;37280 B11712.128;38987 B11712.109;37301 B11712.138;39011 B11712.110;37563 B11712.129;39844 B11712.111;41125 B11712.154;41180 B11712.112;41254 B11712.130;41345 B11712.113;41261 B11712.139;41352 B11712.114;41398 B11712.131;41455 B11712.115"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09706 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2330983) 67108864, degreeTerms% "09706 1;09707 -1;25782 -1;27609 -1;28339 -1;31695 -1;27334 -1;29200 -1;29259 -1;31844 -1;32597 -1;35078 -1;38343 -1;38440 -1;37248 -1;37391 -1;38952 -1;39120 -1;37051 -1;38816 -1;37280 -1;38987 -1;37301 -1;39011 -1;37563 -1;39844 -1;41125 -1;41180 -1;41254 -1;41345 -1;41261 -1;41352 -1;41398 -1;41455 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09707 B11712.83;25782 B11712.146;27609 B11712.100;28339 B11712.124;31695 B11712.101;27334 B11712.136;29200 B11712.102;29259 B11712.125;31844 B11712.103;32597 B11712.142;35078 B11712.104;38343 B11712.126;38440 B11712.105;37248 B11712.150;37391 B11712.106;38952 B11712.164;39120 B11712.107;37051 B11712.145;38816 B11712.108;37280 B11712.128;38987 B11712.109;37301 B11712.138;39011 B11712.110;37563 B11712.129;39844 B11712.111;41125 B11712.154;41180 B11712.112;41254 B11712.130;41345 B11712.113;41261 B11712.139;41352 B11712.114;41398 B11712.131;41455 B11712.115"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09713 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1122079) 33554432, degreeTerms% "09713 1;09719 -1;18272 -1;20195 -1;20203 -1;21162 -1;25011 -1;28635 -1;28649 -1;31508 -1;27596 -1;29159 -1;31660 -1;31793 -1;35077 -1;37374 -1;38429 -1;39096 -1;27606 -1;31693 -1;29198 -1;31842 -1;35080 -1;38441 -1;37392 -1;39121 -1;38808 -1;38978 -1;39005 -1;39838 -1;41181 -1;41346 -1;41353 -1;41456 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09719 B11712.83;18272 B11712.84;20195 B11712.85;20203 B11712.86;21162 B11712.87;25011 B11712.88;28635 B11712.89;28649 B11712.90;31508 B11712.91;27596 B11712.92;29159 B11712.93;31660 B11712.94;31793 B11712.95;35077 B11712.96;37374 B11712.97;38429 B11712.98;39096 B11712.99;27606 B11712.100;31693 B11712.101;29198 B11712.102;31842 B11712.103;35080 B11712.104;38441 B11712.105;37392 B11712.106;39121 B11712.107;38808 B11712.108;38978 B11712.109;39005 B11712.110;39838 B11712.111;41181 B11712.112;41346 B11712.113;41353 B11712.114;41456 B11712.115"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09713 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (184097) 16777216, degreeTerms% "09713 1;09718 -1;18643 -1;20195 -1;20423 -1;21162 -1;28289 -1;28635 -1;31367 -1;31508 -1;27311 -1;29159 -1;29225 -1;31793 -1;37232 -1;37374 -1;38930 -1;39096 -1;28315 -1;31693 -1;29250 -1;31842 -1;38344 -1;38441 -1;38949 -1;39121 -1;37272 -1;38978 -1;37558 -1;39838 -1;41255 -1;41346 -1;41399 -1;41456 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09718 B11712.83;18643 B11712.116;20195 B11712.85;20423 B11712.117;21162 B11712.87;28289 B11712.151;28635 B11712.89;31367 B11712.119;31508 B11712.91;27311 B11712.149;29159 B11712.93;29225 B11712.121;31793 B11712.95;37232 B11712.152;37374 B11712.97;38930 B11712.153;39096 B11712.99;28315 B11712.124;31693 B11712.101;29250 B11712.125;31842 B11712.103;38344 B11712.126;38441 B11712.105;38949 B11712.164;39121 B11712.107;37272 B11712.128;38978 B11712.109;37558 B11712.129;39838 B11712.111;41255 B11712.130;41346 B11712.113;41399 B11712.131;41456 B11712.115"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09713 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-694551) 67108864, degreeTerms% "09713 1;09717 -1;18676 -1;20203 -1;20423 -1;21162 -1;28309 -1;28649 -1;31367 -1;31508 -1;28353 -1;31660 -1;29225 -1;31793 -1;38326 -1;38429 -1;38930 -1;39096 -1;27333 -1;29198 -1;29250 -1;31842 -1;37246 -1;37392 -1;38949 -1;39121 -1;37296 -1;39005 -1;37558 -1;39838 -1;41262 -1;41353 -1;41399 -1;41456 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09717 B11712.83;18676 B11712.132;20203 B11712.86;20423 B11712.117;21162 B11712.87;28309 B11712.133;28649 B11712.90;31367 B11712.119;31508 B11712.91;28353 B11712.134;31660 B11712.94;29225 B11712.121;31793 B11712.95;38326 B11712.135;38429 B11712.98;38930 B11712.153;39096 B11712.99;27333 B11712.136;29198 B11712.102;29250 B11712.125;31842 B11712.103;37246 B11712.168;37392 B11712.106;38949 B11712.164;39121 B11712.107;37296 B11712.138;39005 B11712.110;37558 B11712.129;39838 B11712.111;41262 B11712.139;41353 B11712.114;41399 B11712.131;41456 B11712.115"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09713 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1086225) 33554432, degreeTerms% "09713 1;09716 -1;24219 -1;25011 -1;28289 -1;28635 -1;28309 -1;28649 -1;31367 -1;31508 -1;32596 -1;35077 -1;37232 -1;37374 -1;38326 -1;38429 -1;38930 -1;39096 -1;32600 -1;35080 -1;38344 -1;38441 -1;37246 -1;37392 -1;38949 -1;39121 -1;41134 -1;41181 -1;41255 -1;41346 -1;41262 -1;41353 -1;41399 -1;41456 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09716 B11712.83;24219 B11712.140;25011 B11712.88;28289 B11712.151;28635 B11712.89;28309 B11712.133;28649 B11712.90;31367 B11712.119;31508 B11712.91;32596 B11712.141;35077 B11712.96;37232 B11712.152;37374 B11712.97;38326 B11712.135;38429 B11712.98;38930 B11712.153;39096 B11712.99;32600 B11712.142;35080 B11712.104;38344 B11712.126;38441 B11712.105;37246 B11712.168;37392 B11712.106;38949 B11712.164;39121 B11712.107;41134 B11712.154;41181 B11712.112;41255 B11712.130;41346 B11712.113;41262 B11712.139;41353 B11712.114;41399 B11712.131;41456 B11712.115"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09713 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1446987) 67108864, degreeTerms% "09713 1;09715 -1;25769 -1;27596 -1;27311 -1;29159 -1;28353 -1;31660 -1;29225 -1;31793 -1;32596 -1;35077 -1;37232 -1;37374 -1;38326 -1;38429 -1;38930 -1;39096 -1;37039 -1;38808 -1;37272 -1;38978 -1;37296 -1;39005 -1;37558 -1;39838 -1;41134 -1;41181 -1;41255 -1;41346 -1;41262 -1;41353 -1;41399 -1;41456 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09715 B11712.83;25769 B11712.144;27596 B11712.92;27311 B11712.149;29159 B11712.93;28353 B11712.134;31660 B11712.94;29225 B11712.121;31793 B11712.95;32596 B11712.141;35077 B11712.96;37232 B11712.152;37374 B11712.97;38326 B11712.135;38429 B11712.98;38930 B11712.153;39096 B11712.99;37039 B11712.145;38808 B11712.108;37272 B11712.128;38978 B11712.109;37296 B11712.138;39005 B11712.110;37558 B11712.129;39838 B11712.111;41134 B11712.154;41181 B11712.112;41255 B11712.130;41346 B11712.113;41262 B11712.139;41353 B11712.114;41399 B11712.131;41456 B11712.115"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09713 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1272135) 33554432, degreeTerms% "09713 1;09714 -1;25754 -1;27606 -1;28315 -1;31693 -1;27333 -1;29198 -1;29250 -1;31842 -1;32600 -1;35080 -1;38344 -1;38441 -1;37246 -1;37392 -1;38949 -1;39121 -1;37039 -1;38808 -1;37272 -1;38978 -1;37296 -1;39005 -1;37558 -1;39838 -1;41134 -1;41181 -1;41255 -1;41346 -1;41262 -1;41353 -1;41399 -1;41456 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09714 B11712.83;25754 B11712.146;27606 B11712.100;28315 B11712.124;31693 B11712.101;27333 B11712.136;29198 B11712.102;29250 B11712.125;31842 B11712.103;32600 B11712.142;35080 B11712.104;38344 B11712.126;38441 B11712.105;37246 B11712.168;37392 B11712.106;38949 B11712.164;39121 B11712.107;37039 B11712.145;38808 B11712.108;37272 B11712.128;38978 B11712.109;37296 B11712.138;39005 B11712.110;37558 B11712.129;39838 B11712.111;41134 B11712.154;41181 B11712.112;41255 B11712.130;41346 B11712.113;41262 B11712.139;41353 B11712.114;41399 B11712.131;41456 B11712.115"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09720 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1079) 8388608, degreeTerms% "09720 1;09724 -1;18273 -1;20196 -2;21163 -1;25009 -1;28636 -2;31509 -1;27599 -2;29165 -2;31665 -2;31800 -2;35075 -2;37377 -2;38431 -2;39100 -2;38817 -1;38990 -2;39845 -1;41182 -1;41347 -2;41457 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09724 B11712.147;18273 B11712.84;20196 B11712.85;20196 B11712.86;21163 B11712.87;25009 B11712.88;28636 B11712.89;28636 B11712.90;31509 B11712.91;27599 B11712.92;29165 B11712.93;31665 B11712.94;31800 B11712.95;35075 B11712.96;37377 B11712.97;38431 B11712.98;39100 B11712.99;27599 B11712.100;31665 B11712.101;29165 B11712.102;31800 B11712.103;35075 B11712.104;38431 B11712.105;37377 B11712.106;39100 B11712.107;38817 B11712.108;38990 B11712.109;38990 B11712.110;39845 B11712.111;41182 B11712.112;41347 B11712.113;41347 B11712.114;41457 B11712.115"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09720 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-192797) 67108864, degreeTerms% "09720 1;09723 -1;18649 -1;20196 -1;20430 -1;21163 -1;28293 -1;28636 -1;31368 -1;31509 -1;27317 -1;29165 -1;29237 -2;31800 -2;37238 -1;37377 -1;38935 -2;39100 -2;28342 -1;31665 -1;38328 -1;38431 -1;37283 -1;38990 -1;37564 -1;39845 -1;41256 -1;41347 -1;41400 -1;41457 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09723 B11712.147;18649 B11712.116;20196 B11712.85;20430 B11712.117;21163 B11712.87;28293 B11712.151;28636 B11712.89;31368 B11712.119;31509 B11712.91;27317 B11712.149;29165 B11712.93;29237 B11712.121;31800 B11712.95;37238 B11712.152;37377 B11712.97;38935 B11712.153;39100 B11712.99;28342 B11712.124;31665 B11712.101;29237 B11712.125;31800 B11712.103;38328 B11712.126;38431 B11712.105;38935 B11712.164;39100 B11712.107;37283 B11712.128;38990 B11712.109;37564 B11712.129;39845 B11712.111;41256 B11712.130;41347 B11712.113;41400 B11712.131;41457 B11712.115"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09720 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-192797) 67108864, degreeTerms% "09720 1;09723 -1;18649 -1;20196 -1;20430 -1;21163 -1;28293 -1;28636 -1;31368 -1;31509 -1;28342 -1;31665 -1;29237 -2;31800 -2;38328 -1;38431 -1;38935 -2;39100 -2;27317 -1;29165 -1;37238 -1;37377 -1;37283 -1;38990 -1;37564 -1;39845 -1;41256 -1;41347 -1;41400 -1;41457 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09723 B11712.147;18649 B11712.116;20196 B11712.85;20430 B11712.117;21163 B11712.87;28293 B11712.151;28636 B11712.89;31368 B11712.119;31509 B11712.91;27317 B11712.149;29165 B11712.93;29237 B11712.121;31800 B11712.95;37238 B11712.152;37377 B11712.97;38935 B11712.153;39100 B11712.99;28342 B11712.124;31665 B11712.101;29237 B11712.125;31800 B11712.103;38328 B11712.126;38431 B11712.105;38935 B11712.164;39100 B11712.107;37283 B11712.128;38990 B11712.109;37564 B11712.129;39845 B11712.111;41256 B11712.130;41347 B11712.113;41400 B11712.131;41457 B11712.115"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09720 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-7585399) 67108864, degreeTerms% "09720 1;09722 -1;24213 -1;25009 -1;28293 -2;28636 -2;31368 -1;31509 -1;32588 -2;35075 -2;37238 -2;37377 -2;38328 -2;38431 -2;38935 -2;39100 -2;41126 -1;41182 -1;41256 -2;41347 -2;41400 -1;41457 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09722 B11712.147;24213 B11712.140;25009 B11712.88;28293 B11712.151;28636 B11712.89;28293 B11712.166;28636 B11712.90;31368 B11712.119;31509 B11712.91;32588 B11712.141;35075 B11712.96;37238 B11712.152;37377 B11712.97;38328 B11712.135;38431 B11712.98;38935 B11712.153;39100 B11712.99;32588 B11712.142;35075 B11712.104;38328 B11712.126;38431 B11712.105;37238 B11712.167;37377 B11712.106;38935 B11712.164;39100 B11712.107;41126 B11712.154;41182 B11712.112;41256 B11712.130;41347 B11712.113;41256 B11712.139;41347 B11712.114;41400 B11712.131;41457 B11712.115"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09720 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3412745) 67108864, degreeTerms% "09720 1;09721 -1;25772 -1;27599 -1;27317 -1;29165 -1;28342 -1;31665 -1;29237 -1;31800 -1;32588 -1;35075 -1;37238 -1;37377 -1;38328 -1;38431 -1;38935 -1;39100 -1;37052 -1;38817 -1;37283 -2;38990 -2;37564 -1;39845 -1;41126 -1;41182 -1;41256 -2;41347 -2;41400 -1;41457 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09721 B11712.147;25772 B11712.144;27599 B11712.92;27317 B11712.149;29165 B11712.93;28342 B11712.134;31665 B11712.94;29237 B11712.121;31800 B11712.95;32588 B11712.141;35075 B11712.96;37238 B11712.152;37377 B11712.97;38328 B11712.135;38431 B11712.98;38935 B11712.153;39100 B11712.99;37052 B11712.145;38817 B11712.108;37283 B11712.128;38990 B11712.109;37283 B11712.138;38990 B11712.110;37564 B11712.129;39845 B11712.111;41126 B11712.154;41182 B11712.112;41256 B11712.130;41347 B11712.113;41256 B11712.139;41347 B11712.114;41400 B11712.131;41457 B11712.115"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09720 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3412745) 67108864, degreeTerms% "09720 1;09721 -1;25772 -1;27599 -1;28342 -1;31665 -1;27317 -1;29165 -1;29237 -1;31800 -1;32588 -1;35075 -1;38328 -1;38431 -1;37238 -1;37377 -1;38935 -1;39100 -1;37052 -1;38817 -1;37283 -2;38990 -2;37564 -1;39845 -1;41126 -1;41182 -1;41256 -2;41347 -2;41400 -1;41457 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09721 B11712.147;25772 B11712.144;27599 B11712.92;27317 B11712.149;29165 B11712.93;28342 B11712.134;31665 B11712.94;29237 B11712.121;31800 B11712.95;32588 B11712.141;35075 B11712.96;37238 B11712.152;37377 B11712.97;38328 B11712.135;38431 B11712.98;38935 B11712.153;39100 B11712.99;37052 B11712.145;38817 B11712.108;37283 B11712.128;38990 B11712.109;37283 B11712.138;38990 B11712.110;37564 B11712.129;39845 B11712.111;41126 B11712.154;41182 B11712.112;41256 B11712.130;41347 B11712.113;41256 B11712.139;41347 B11712.114;41400 B11712.131;41457 B11712.115"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09725 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-440373) 16777216, degreeTerms% "09725 1;09731 -1;18274 -1;20197 -1;20200 -1;21164 -1;25012 -1;28637 -1;28645 -1;31510 -1;27597 -1;29164 -1;31664 -1;31799 -1;35076 -1;37378 -1;38432 -1;39101 -1;27603 -1;31672 -1;29173 -1;31809 -1;35082 -1;38435 -1;37382 -1;39106 -1;38810 -1;38989 -1;38981 -1;39840 -1;41183 -1;41348 -1;41350 -1;41458 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09731 B11712.83;18274 B11712.84;20197 B11712.85;20200 B11712.86;21164 B11712.87;25012 B11712.88;28637 B11712.89;28645 B11712.90;31510 B11712.91;27597 B11712.92;29164 B11712.93;31664 B11712.94;31799 B11712.95;35076 B11712.96;37378 B11712.97;38432 B11712.98;39101 B11712.99;27603 B11712.100;31672 B11712.101;29173 B11712.102;31809 B11712.103;35082 B11712.104;38435 B11712.105;37382 B11712.106;39106 B11712.107;38810 B11712.161;38989 B11712.109;38981 B11712.110;39840 B11712.162;41183 B11712.112;41348 B11712.113;41350 B11712.114;41458 B11712.115"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11840
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11856

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09725 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3310549) 67108864, degreeTerms% "09725 1;09730 -1;18648 -1;20197 -1;20425 -1;21164 -1;28295 -1;28637 -1;31370 -1;31510 -1;27315 -1;29164 -1;29235 -1;31799 -1;37236 -1;37378 -1;38934 -1;39101 -1;28341 -1;31672 -1;29229 -1;31809 -1;38334 -1;38435 -1;38942 -1;39106 -1;37282 -1;38989 -1;37560 -1;39840 -1;41257 -1;41348 -1;41401 -1;41458 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09730 B11712.83;18648 B11712.116;20197 B11712.85;20425 B11712.163;21164 B11712.87;28295 B11712.151;28637 B11712.89;31370 B11712.119;31510 B11712.91;27315 B11712.149;29164 B11712.93;29235 B11712.121;31799 B11712.95;37236 B11712.152;37378 B11712.97;38934 B11712.153;39101 B11712.99;28341 B11712.124;31672 B11712.101;29229 B11712.125;31809 B11712.103;38334 B11712.126;38435 B11712.105;38942 B11712.164;39106 B11712.107;37282 B11712.128;38989 B11712.109;37560 B11712.165;39840 B11712.162;41257 B11712.130;41348 B11712.113;41401 B11712.131;41458 B11712.115"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09725 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (321691) 16777216, degreeTerms% "09725 1;09729 -1;18656 -1;20200 -1;20425 -1;21164 -1;28305 -1;28645 -1;31370 -1;31510 -1;28318 -1;31664 -1;29235 -1;31799 -1;38329 -1;38432 -1;38934 -1;39101 -1;27322 -1;29173 -1;29229 -1;31809 -1;37243 -1;37382 -1;38942 -1;39106 -1;37275 -1;38981 -1;37560 -1;39840 -1;41259 -1;41350 -1;41401 -1;41458 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09729 B11712.83;18656 B11712.132;20200 B11712.86;20425 B11712.163;21164 B11712.87;28305 B11712.166;28645 B11712.90;31370 B11712.119;31510 B11712.91;28318 B11712.134;31664 B11712.94;29235 B11712.121;31799 B11712.95;38329 B11712.135;38432 B11712.98;38934 B11712.153;39101 B11712.99;27322 B11712.136;29173 B11712.102;29229 B11712.125;31809 B11712.103;37243 B11712.168;37382 B11712.106;38942 B11712.164;39106 B11712.107;37275 B11712.138;38981 B11712.110;37560 B11712.165;39840 B11712.162;41259 B11712.139;41350 B11712.114;41401 B11712.131;41458 B11712.115"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09725 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-861225) 33554432, degreeTerms% "09725 1;09728 -1;24220 -1;25012 -1;28295 -1;28637 -1;28305 -1;28645 -1;31370 -1;31510 -1;32591 -1;35076 -1;37236 -1;37378 -1;38329 -1;38432 -1;38934 -1;39101 -1;32605 -1;35082 -1;38334 -1;38435 -1;37243 -1;37382 -1;38942 -1;39106 -1;41132 -1;41183 -1;41257 -1;41348 -1;41259 -1;41350 -1;41401 -1;41458 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09728 B11712.83;24220 B11712.140;25012 B11712.88;28295 B11712.151;28637 B11712.89;28305 B11712.166;28645 B11712.90;31370 B11712.119;31510 B11712.91;32591 B11712.141;35076 B11712.96;37236 B11712.152;37378 B11712.97;38329 B11712.135;38432 B11712.98;38934 B11712.153;39101 B11712.99;32605 B11712.142;35082 B11712.104;38334 B11712.126;38435 B11712.105;37243 B11712.168;37382 B11712.106;38942 B11712.164;39106 B11712.107;41132 B11712.154;41183 B11712.112;41257 B11712.130;41348 B11712.113;41259 B11712.139;41350 B11712.114;41401 B11712.131;41458 B11712.115"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09725 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3237261) 67108864, degreeTerms% "09725 1;09727 -1;25750 -1;27597 -1;27315 -1;29164 -1;28318 -1;31664 -1;29235 -1;31799 -1;32591 -1;35076 -1;37236 -1;37378 -1;38329 -1;38432 -1;38934 -1;39101 -1;37042 -1;38810 -1;37282 -1;38989 -1;37275 -1;38981 -1;37560 -1;39840 -1;41132 -1;41183 -1;41257 -1;41348 -1;41259 -1;41350 -1;41401 -1;41458 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09727 B11712.83;25750 B11712.144;27597 B11712.92;27315 B11712.149;29164 B11712.93;28318 B11712.134;31664 B11712.94;29235 B11712.121;31799 B11712.95;32591 B11712.141;35076 B11712.96;37236 B11712.152;37378 B11712.97;38329 B11712.135;38432 B11712.98;38934 B11712.153;39101 B11712.99;37042 B11712.158;38810 B11712.161;37282 B11712.128;38989 B11712.109;37275 B11712.138;38981 B11712.110;37560 B11712.165;39840 B11712.162;41132 B11712.154;41183 B11712.112;41257 B11712.130;41348 B11712.113;41259 B11712.139;41350 B11712.114;41401 B11712.131;41458 B11712.115"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09725 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-79453) 67108864, degreeTerms% "09725 1;09726 -1;25776 -1;27603 -1;28341 -1;31672 -1;27322 -1;29173 -1;29229 -1;31809 -1;32605 -1;35082 -1;38334 -1;38435 -1;37243 -1;37382 -1;38942 -1;39106 -1;37042 -1;38810 -1;37282 -1;38989 -1;37275 -1;38981 -1;37560 -1;39840 -1;41132 -1;41183 -1;41257 -1;41348 -1;41259 -1;41350 -1;41401 -1;41458 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09726 B11712.83;25776 B11712.146;27603 B11712.100;28341 B11712.124;31672 B11712.101;27322 B11712.136;29173 B11712.102;29229 B11712.125;31809 B11712.103;32605 B11712.142;35082 B11712.104;38334 B11712.126;38435 B11712.105;37243 B11712.168;37382 B11712.106;38942 B11712.164;39106 B11712.107;37042 B11712.158;38810 B11712.161;37282 B11712.128;38989 B11712.109;37275 B11712.138;38981 B11712.110;37560 B11712.165;39840 B11712.162;41132 B11712.154;41183 B11712.112;41257 B11712.130;41348 B11712.113;41259 B11712.139;41350 B11712.114;41401 B11712.131;41458 B11712.115"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09732 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-743933) 67108864, degreeTerms% "09732 1;09738 -1;18275 -1;20198 -1;20204 -1;21165 -1;25015 -1;28644 -1;28651 -1;31512 -1;27600 -1;29167 -1;31667 -1;31802 -1;35086 -1;37379 -1;38433 -1;39102 -1;27604 -1;31691 -1;29197 -1;31841 -1;35083 -1;38444 -1;37393 -1;39122 -1;38807 -1;38977 -1;39004 -1;39837 -1;41184 -1;41349 -1;41354 -1;41459 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09738 B11712.83;18275 B11712.84;20198 B11712.85;20204 B11712.86;21165 B11712.87;25015 B11712.88;28644 B11712.89;28651 B11712.90;31512 B11712.91;27600 B11712.92;29167 B11712.93;31667 B11712.94;31802 B11712.95;35086 B11712.96;37379 B11712.97;38433 B11712.98;39102 B11712.99;27604 B11712.100;31691 B11712.101;29197 B11712.102;31841 B11712.103;35083 B11712.104;38444 B11712.105;37393 B11712.106;39122 B11712.107;38807 B11712.108;38977 B11712.109;39004 B11712.110;39837 B11712.111;41184 B11712.112;41349 B11712.113;41354 B11712.114;41459 B11712.115"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09732 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-382059) 8388608, degreeTerms% "09732 1;09737 -1;18650 -1;20198 -1;20422 -1;21165 -1;28303 -1;28644 -1;31372 -1;31512 -1;27318 -1;29167 -1;29224 -1;31802 -1;37240 -1;37379 -1;38938 -1;39102 -1;28312 -1;31691 -1;29248 -1;31841 -1;38347 -1;38444 -1;38948 -1;39122 -1;37271 -1;38977 -1;37557 -1;39837 -1;41258 -1;41349 -1;41402 -1;41459 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09737 B11712.83;18650 B11712.116;20198 B11712.85;20422 B11712.117;21165 B11712.87;28303 B11712.151;28644 B11712.89;31372 B11712.119;31512 B11712.91;27318 B11712.120;29167 B11712.93;29224 B11712.121;31802 B11712.95;37240 B11712.152;37379 B11712.97;38938 B11712.153;39102 B11712.99;28312 B11712.124;31691 B11712.101;29248 B11712.125;31841 B11712.103;38347 B11712.126;38444 B11712.105;38948 B11712.164;39122 B11712.107;37271 B11712.128;38977 B11712.109;37557 B11712.129;39837 B11712.111;41258 B11712.130;41349 B11712.113;41402 B11712.131;41459 B11712.115"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09732 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-256871) 8388608, degreeTerms% "09732 1;09736 -1;18675 -1;20204 -1;20422 -1;21165 -1;28310 -1;28651 -1;31372 -1;31512 -1;28352 -1;31667 -1;29224 -1;31802 -1;38332 -1;38433 -1;38938 -1;39102 -1;27332 -1;29197 -1;29248 -1;31841 -1;37245 -1;37393 -1;38948 -1;39122 -1;37295 -1;39004 -1;37557 -1;39837 -1;41263 -1;41354 -1;41402 -1;41459 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09736 B11712.83;18675 B11712.132;20204 B11712.86;20422 B11712.117;21165 B11712.87;28310 B11712.133;28651 B11712.90;31372 B11712.119;31512 B11712.91;28352 B11712.134;31667 B11712.94;29224 B11712.121;31802 B11712.95;38332 B11712.135;38433 B11712.98;38938 B11712.153;39102 B11712.99;27332 B11712.136;29197 B11712.102;29248 B11712.125;31841 B11712.103;37245 B11712.167;37393 B11712.106;38948 B11712.164;39122 B11712.107;37295 B11712.138;39004 B11712.110;37557 B11712.129;39837 B11712.111;41263 B11712.139;41354 B11712.114;41402 B11712.131;41459 B11712.115"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09732 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-781237) 16777216, degreeTerms% "09732 1;09735 -1;24235 -1;25015 -1;28303 -1;28644 -1;28310 -1;28651 -1;31372 -1;31512 -1;32641 -1;35086 -1;37240 -1;37379 -1;38332 -1;38433 -1;38938 -1;39102 -1;32621 -1;35083 -1;38347 -1;38444 -1;37245 -1;37393 -1;38948 -1;39122 -1;41141 -1;41184 -1;41258 -1;41349 -1;41263 -1;41354 -1;41402 -1;41459 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09735 B11712.83;24235 B11712.140;25015 B11712.88;28303 B11712.151;28644 B11712.89;28310 B11712.133;28651 B11712.90;31372 B11712.119;31512 B11712.91;32641 B11712.141;35086 B11712.96;37240 B11712.152;37379 B11712.97;38332 B11712.135;38433 B11712.98;38938 B11712.153;39102 B11712.99;32621 B11712.142;35083 B11712.104;38347 B11712.126;38444 B11712.105;37245 B11712.167;37393 B11712.106;38948 B11712.164;39122 B11712.107;41141 B11712.143;41184 B11712.112;41258 B11712.130;41349 B11712.113;41263 B11712.139;41354 B11712.114;41402 B11712.131;41459 B11712.115"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09732 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2203941) 67108864, degreeTerms% "09732 1;09734 -1;25773 -1;27600 -1;27318 -1;29167 -1;28352 -1;31667 -1;29224 -1;31802 -1;32641 -1;35086 -1;37240 -1;37379 -1;38332 -1;38433 -1;38938 -1;39102 -1;37037 -1;38807 -1;37271 -1;38977 -1;37295 -1;39004 -1;37557 -1;39837 -1;41141 -1;41184 -1;41258 -1;41349 -1;41263 -1;41354 -1;41402 -1;41459 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09734 B11712.83;25773 B11712.144;27600 B11712.92;27318 B11712.120;29167 B11712.93;28352 B11712.134;31667 B11712.94;29224 B11712.121;31802 B11712.95;32641 B11712.141;35086 B11712.96;37240 B11712.152;37379 B11712.97;38332 B11712.135;38433 B11712.98;38938 B11712.153;39102 B11712.99;37037 B11712.145;38807 B11712.108;37271 B11712.128;38977 B11712.109;37295 B11712.138;39004 B11712.110;37557 B11712.129;39837 B11712.111;41141 B11712.143;41184 B11712.112;41258 B11712.130;41349 B11712.113;41263 B11712.139;41354 B11712.114;41402 B11712.131;41459 B11712.115"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09732 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-707005) 67108864, degreeTerms% "09732 1;09733 -1;25747 -1;27604 -1;28312 -1;31691 -1;27332 -1;29197 -1;29248 -1;31841 -1;32621 -1;35083 -1;38347 -1;38444 -1;37245 -1;37393 -1;38948 -1;39122 -1;37037 -1;38807 -1;37271 -1;38977 -1;37295 -1;39004 -1;37557 -1;39837 -1;41141 -1;41184 -1;41258 -1;41349 -1;41263 -1;41354 -1;41402 -1;41459 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09733 B11712.83;25747 B11712.146;27604 B11712.100;28312 B11712.124;31691 B11712.101;27332 B11712.136;29197 B11712.102;29248 B11712.125;31841 B11712.103;32621 B11712.142;35083 B11712.104;38347 B11712.126;38444 B11712.105;37245 B11712.167;37393 B11712.106;38948 B11712.164;39122 B11712.107;37037 B11712.145;38807 B11712.108;37271 B11712.128;38977 B11712.109;37295 B11712.138;39004 B11712.110;37557 B11712.129;39837 B11712.111;41141 B11712.143;41184 B11712.112;41258 B11712.130;41349 B11712.113;41263 B11712.139;41354 B11712.114;41402 B11712.131;41459 B11712.115"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09739 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2443863) 67108864, degreeTerms% "09739 1;09743 -1;18276 -1;20201 -2;21166 -1;25016 -1;28646 -2;31513 -1;27601 -2;29172 -2;31671 -2;31808 -2;35085 -2;37383 -2;38436 -2;39107 -2;38809 -1;38980 -2;39839 -1;41185 -1;41351 -2;41460 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09743 B11712.147;18276 B11712.84;20201 B11712.85;20201 B11712.86;21166 B11712.87;25016 B11712.88;28646 B11712.89;28646 B11712.90;31513 B11712.91;27601 B11712.92;29172 B11712.93;31671 B11712.94;31808 B11712.95;35085 B11712.96;37383 B11712.97;38436 B11712.98;39107 B11712.99;27601 B11712.100;31671 B11712.101;29172 B11712.102;31808 B11712.103;35085 B11712.104;38436 B11712.105;37383 B11712.106;39107 B11712.107;38809 B11712.108;38980 B11712.109;38980 B11712.110;39839 B11712.111;41185 B11712.112;41351 B11712.113;41351 B11712.114;41460 B11712.115"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09739 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-5044157) 67108864, degreeTerms% "09739 1;09742 -1;18655 -1;20201 -1;20424 -1;21166 -1;28307 -1;28646 -1;31373 -1;31513 -1;27321 -1;29172 -1;29227 -2;31808 -2;37242 -1;37383 -1;38941 -2;39107 -2;28317 -1;31671 -1;38335 -1;38436 -1;37274 -1;38980 -1;37559 -1;39839 -1;41260 -1;41351 -1;41403 -1;41460 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09742 B11712.147;18655 B11712.116;20201 B11712.85;20424 B11712.117;21166 B11712.87;28307 B11712.151;28646 B11712.89;31373 B11712.119;31513 B11712.91;27321 B11712.120;29172 B11712.93;29227 B11712.121;31808 B11712.95;37242 B11712.152;37383 B11712.97;38941 B11712.153;39107 B11712.99;28317 B11712.124;31671 B11712.101;29227 B11712.125;31808 B11712.103;38335 B11712.126;38436 B11712.105;38941 B11712.164;39107 B11712.107;37274 B11712.128;38980 B11712.109;37559 B11712.129;39839 B11712.111;41260 B11712.130;41351 B11712.113;41403 B11712.131;41460 B11712.115"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09739 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-5044157) 67108864, degreeTerms% "09739 1;09742 -1;18655 -1;20201 -1;20424 -1;21166 -1;28307 -1;28646 -1;31373 -1;31513 -1;28317 -1;31671 -1;29227 -2;31808 -2;38335 -1;38436 -1;38941 -2;39107 -2;27321 -1;29172 -1;37242 -1;37383 -1;37274 -1;38980 -1;37559 -1;39839 -1;41260 -1;41351 -1;41403 -1;41460 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09742 B11712.147;18655 B11712.116;20201 B11712.85;20424 B11712.117;21166 B11712.87;28307 B11712.151;28646 B11712.89;31373 B11712.119;31513 B11712.91;27321 B11712.120;29172 B11712.93;29227 B11712.121;31808 B11712.95;37242 B11712.152;37383 B11712.97;38941 B11712.153;39107 B11712.99;28317 B11712.124;31671 B11712.101;29227 B11712.125;31808 B11712.103;38335 B11712.126;38436 B11712.105;38941 B11712.164;39107 B11712.107;37274 B11712.128;38980 B11712.109;37559 B11712.129;39839 B11712.111;41260 B11712.130;41351 B11712.113;41403 B11712.131;41460 B11712.115"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09739 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3871001) 33554432, degreeTerms% "09739 1;09741 -1;24236 -1;25016 -1;28307 -2;28646 -2;31373 -1;31513 -1;32626 -2;35085 -2;37242 -2;37383 -2;38335 -2;38436 -2;38941 -2;39107 -2;41142 -1;41185 -1;41260 -2;41351 -2;41403 -1;41460 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09741 B11712.147;24236 B11712.140;25016 B11712.88;28307 B11712.151;28646 B11712.89;28307 B11712.166;28646 B11712.90;31373 B11712.119;31513 B11712.91;32626 B11712.141;35085 B11712.96;37242 B11712.152;37383 B11712.97;38335 B11712.135;38436 B11712.98;38941 B11712.153;39107 B11712.99;32626 B11712.142;35085 B11712.104;38335 B11712.126;38436 B11712.105;37242 B11712.167;37383 B11712.106;38941 B11712.164;39107 B11712.107;41142 B11712.143;41185 B11712.112;41260 B11712.130;41351 B11712.113;41260 B11712.139;41351 B11712.114;41403 B11712.131;41460 B11712.115"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09739 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2729051) 67108864, degreeTerms% "09739 1;09740 -1;25751 -1;27601 -1;27321 -1;29172 -1;28317 -1;31671 -1;29227 -1;31808 -1;32626 -1;35085 -1;37242 -1;37383 -1;38335 -1;38436 -1;38941 -1;39107 -1;37040 -1;38809 -1;37274 -2;38980 -2;37559 -1;39839 -1;41142 -1;41185 -1;41260 -2;41351 -2;41403 -1;41460 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09740 B11712.147;25751 B11712.144;27601 B11712.92;27321 B11712.120;29172 B11712.93;28317 B11712.134;31671 B11712.94;29227 B11712.121;31808 B11712.95;32626 B11712.141;35085 B11712.96;37242 B11712.152;37383 B11712.97;38335 B11712.135;38436 B11712.98;38941 B11712.153;39107 B11712.99;37040 B11712.145;38809 B11712.108;37274 B11712.128;38980 B11712.109;37274 B11712.138;38980 B11712.110;37559 B11712.129;39839 B11712.111;41142 B11712.143;41185 B11712.112;41260 B11712.130;41351 B11712.113;41260 B11712.139;41351 B11712.114;41403 B11712.131;41460 B11712.115"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11856
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11872

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09739 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2729051) 67108864, degreeTerms% "09739 1;09740 -1;25751 -1;27601 -1;28317 -1;31671 -1;27321 -1;29172 -1;29227 -1;31808 -1;32626 -1;35085 -1;38335 -1;38436 -1;37242 -1;37383 -1;38941 -1;39107 -1;37040 -1;38809 -1;37274 -2;38980 -2;37559 -1;39839 -1;41142 -1;41185 -1;41260 -2;41351 -2;41403 -1;41460 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09740 B11712.147;25751 B11712.144;27601 B11712.92;27321 B11712.120;29172 B11712.93;28317 B11712.134;31671 B11712.94;29227 B11712.121;31808 B11712.95;32626 B11712.141;35085 B11712.96;37242 B11712.152;37383 B11712.97;38335 B11712.135;38436 B11712.98;38941 B11712.153;39107 B11712.99;37040 B11712.145;38809 B11712.108;37274 B11712.128;38980 B11712.109;37274 B11712.138;38980 B11712.110;37559 B11712.129;39839 B11712.111;41142 B11712.143;41185 B11712.112;41260 B11712.130;41351 B11712.113;41260 B11712.139;41351 B11712.114;41403 B11712.131;41460 B11712.115"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09744 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-729959) 8388608, degreeTerms% "09744 1;09746 -1;18277 -1;20205 -2;21167 -1;24869 -1;28654 -4;31516 -2;27474 -2;29709 -2;32341 -2;33539 -2;37091 -2;38505 -2;39279 -4;31376 -1;39123 -2;41150 -1;41480 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09746 B11712.169;18277 B11712.170;20205 B11712.171;20205 B11712.172;21167 B11712.173;24869 B11712.174;28654 B11712.175;28654 B11712.176;31516 B11712.177;27474 B11712.178;29709 B11712.179;32341 B11712.180;33539 B11712.181;28654 B11712.182;37091 B11712.183;38505 B11712.184;39279 B11712.185;27474 B11712.186;32341 B11712.187;29709 B11712.188;33539 B11712.189;28654 B11712.190;38505 B11712.191;37091 B11712.192;39279 B11712.193;31376 B11712.194;39123 B11712.195;39123 B11712.196;41150 B11712.197;31516 B11712.198;39279 B11712.199;39279 B11712.200;41480 B11712.201"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09744 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-270797) 67108864, degreeTerms% "09744 1;09745 -1;19038 -1;20205 -1;21090 -1;21167 -1;27474 -1;28654 -1;31376 -1;31516 -1;27778 -1;29709 -2;33315 -3;33539 -3;37091 -1;39123 -3;39279 -3;32137 -1;32341 -2;38505 -1;41121 -1;41150 -2;41480 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09745 B11712.202;19038 B11712.203;20205 B11712.171;21090 B11712.204;21167 B11712.173;27474 B11712.205;28654 B11712.175;31376 B11712.206;31516 B11712.177;27778 B11712.207;29709 B11712.179;33315 B11712.208;33539 B11712.181;29709 B11712.209;37091 B11712.183;39123 B11712.210;39279 B11712.185;32137 B11712.211;32341 B11712.187;33315 B11712.212;33539 B11712.189;32341 B11712.213;38505 B11712.191;39123 B11712.214;39279 B11712.193;33315 B11712.215;39123 B11712.195;41121 B11712.216;41150 B11712.197;33539 B11712.217;39279 B11712.199;41150 B11712.218;41480 B11712.201"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09744 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-270797) 67108864, degreeTerms% "09744 1;09745 -1;19038 -1;20205 -1;21090 -1;21167 -1;27474 -1;28654 -1;31376 -1;31516 -1;32137 -1;32341 -2;33315 -3;33539 -3;38505 -1;39123 -3;39279 -3;27778 -1;29709 -2;37091 -1;41121 -1;41150 -2;41480 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09745 B11712.202;19038 B11712.203;20205 B11712.171;21090 B11712.204;21167 B11712.173;27474 B11712.205;28654 B11712.175;31376 B11712.206;31516 B11712.177;27778 B11712.207;29709 B11712.179;33315 B11712.208;33539 B11712.181;29709 B11712.209;37091 B11712.183;39123 B11712.210;39279 B11712.185;32137 B11712.211;32341 B11712.187;33315 B11712.212;33539 B11712.189;32341 B11712.213;38505 B11712.191;39123 B11712.214;39279 B11712.193;33315 B11712.215;39123 B11712.195;41121 B11712.216;41150 B11712.197;33539 B11712.217;39279 B11712.199;41150 B11712.218;41480 B11712.201"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09744 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-729959) 8388608, degreeTerms% "09744 1;09746 -1;18277 -1;24869 -1;27474 -2;28654 -4;31376 -1;31516 -2;20205 -2;29709 -2;37091 -2;32341 -2;38505 -2;39123 -2;39279 -4;21167 -1;33539 -2;41150 -1;41480 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09746 B11712.169;18277 B11712.170;20205 B11712.171;20205 B11712.172;21167 B11712.173;24869 B11712.174;28654 B11712.175;28654 B11712.176;31516 B11712.177;27474 B11712.178;29709 B11712.179;32341 B11712.180;33539 B11712.181;28654 B11712.182;37091 B11712.183;38505 B11712.184;39279 B11712.185;27474 B11712.186;32341 B11712.187;29709 B11712.188;33539 B11712.189;28654 B11712.190;38505 B11712.191;37091 B11712.192;39279 B11712.193;31376 B11712.194;39123 B11712.195;39123 B11712.196;41150 B11712.197;31516 B11712.198;39279 B11712.199;39279 B11712.200;41480 B11712.201"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09744 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-270797) 67108864, degreeTerms% "09744 1;09745 -1;19038 -1;27474 -1;27778 -1;29709 -2;32137 -1;32341 -2;33315 -3;33539 -3;20205 -1;28654 -1;37091 -1;38505 -1;39123 -3;39279 -3;21090 -1;31376 -1;41121 -1;41150 -2;21167 -1;31516 -1;41480 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09745 B11712.202;19038 B11712.203;20205 B11712.171;21090 B11712.204;21167 B11712.173;27474 B11712.205;28654 B11712.175;31376 B11712.206;31516 B11712.177;27778 B11712.207;29709 B11712.179;33315 B11712.208;33539 B11712.181;29709 B11712.209;37091 B11712.183;39123 B11712.210;39279 B11712.185;32137 B11712.211;32341 B11712.187;33315 B11712.212;33539 B11712.189;32341 B11712.213;38505 B11712.191;39123 B11712.214;39279 B11712.193;33315 B11712.215;39123 B11712.195;41121 B11712.216;41150 B11712.197;33539 B11712.217;39279 B11712.199;41150 B11712.218;41480 B11712.201"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09744 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-270797) 67108864, degreeTerms% "09744 1;09745 -1;19038 -1;27474 -1;32137 -1;32341 -2;27778 -1;29709 -2;33315 -3;33539 -3;20205 -1;28654 -1;38505 -1;37091 -1;39123 -3;39279 -3;21090 -1;31376 -1;41121 -1;41150 -2;21167 -1;31516 -1;41480 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09745 B11712.202;19038 B11712.203;20205 B11712.171;21090 B11712.204;21167 B11712.173;27474 B11712.205;28654 B11712.175;31376 B11712.206;31516 B11712.177;27778 B11712.207;29709 B11712.179;33315 B11712.208;33539 B11712.181;29709 B11712.209;37091 B11712.183;39123 B11712.210;39279 B11712.185;32137 B11712.211;32341 B11712.187;33315 B11712.212;33539 B11712.189;32341 B11712.213;38505 B11712.191;39123 B11712.214;39279 B11712.193;33315 B11712.215;39123 B11712.195;41121 B11712.216;41150 B11712.197;33539 B11712.217;39279 B11712.199;41150 B11712.218;41480 B11712.201"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09747 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-5743673) 33554432, degreeTerms% "09747 1;09753 -1;18278 -1;20206 -1;20207 -1;21169 -1;24870 -1;28656 -1;28657 -1;31518 -1;27466 -1;29700 -1;32333 -1;33530 -1;28658 -1;37092 -1;38506 -1;39280 -1;27475 -1;32342 -1;29711 -1;33540 -1;28661 -1;38507 -1;37094 -1;39281 -1;31378 -1;39127 -1;39132 -1;41151 -1;31519 -1;39283 -1;39288 -1;41481 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09753 B11712.219;18278 B11712.170;20206 B11712.171;20207 B11712.172;21169 B11712.173;24870 B11712.174;28656 B11712.175;28657 B11712.176;31518 B11712.177;27466 B11712.178;29700 B11712.179;32333 B11712.180;33530 B11712.181;28658 B11712.182;37092 B11712.183;38506 B11712.184;39280 B11712.185;27475 B11712.186;32342 B11712.187;29711 B11712.188;33540 B11712.189;28661 B11712.190;38507 B11712.191;37094 B11712.192;39281 B11712.193;31378 B11712.194;39127 B11712.195;39132 B11712.196;41151 B11712.197;31519 B11712.198;39283 B11712.199;39288 B11712.200;41481 B11712.201"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09747 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (903291) 67108864, degreeTerms% "09747 1;09752 -1;19039 -1;20206 -1;21091 -1;21169 -1;27479 -1;28656 -1;31377 -1;31518 -1;27763 -1;29700 -1;33306 -1;33530 -1;29712 -1;37092 -1;39124 -1;39280 -1;32138 -1;32342 -1;33316 -1;33540 -1;32343 -1;38507 -1;39125 -1;39281 -1;33317 -1;39127 -1;41122 -1;41151 -1;33542 -1;39283 -1;41154 -1;41481 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09752 B11712.219;19039 B11712.203;20206 B11712.171;21091 B11712.204;21169 B11712.173;27479 B11712.205;28656 B11712.175;31377 B11712.206;31518 B11712.177;27763 B11712.220;29700 B11712.179;33306 B11712.208;33530 B11712.181;29712 B11712.209;37092 B11712.183;39124 B11712.210;39280 B11712.185;32138 B11712.211;32342 B11712.187;33316 B11712.212;33540 B11712.189;32343 B11712.213;38507 B11712.191;39125 B11712.214;39281 B11712.193;33317 B11712.215;39127 B11712.195;41122 B11712.216;41151 B11712.197;33542 B11712.217;39283 B11712.199;41154 B11712.218;41481 B11712.201"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09747 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3416569) 33554432, degreeTerms% "09747 1;09751 -1;19040 -1;20207 -1;21091 -1;21169 -1;27481 -1;28657 -1;31377 -1;31518 -1;32129 -1;32333 -1;33306 -1;33530 -1;32346 -1;38506 -1;39124 -1;39280 -1;27779 -1;29711 -1;33316 -1;33540 -1;29717 -1;37094 -1;39125 -1;39281 -1;33321 -1;39132 -1;41122 -1;41151 -1;33546 -1;39288 -1;41154 -1;41481 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09751 B11712.219;19040 B11712.221;20207 B11712.172;21091 B11712.204;21169 B11712.173;27481 B11712.222;28657 B11712.176;31377 B11712.206;31518 B11712.177;32129 B11712.223;32333 B11712.180;33306 B11712.208;33530 B11712.181;32346 B11712.224;38506 B11712.184;39124 B11712.210;39280 B11712.185;27779 B11712.225;29711 B11712.188;33316 B11712.212;33540 B11712.189;29717 B11712.226;37094 B11712.192;39125 B11712.214;39281 B11712.193;33321 B11712.227;39132 B11712.196;41122 B11712.216;41151 B11712.197;33546 B11712.228;39288 B11712.200;41154 B11712.218;41481 B11712.201"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09747 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-523871) 4194304, degreeTerms% "09747 1;09750 -1;18280 -1;24870 -1;27479 -1;28656 -1;27481 -1;28657 -1;31377 -1;31518 -1;20208 -1;28658 -1;29712 -1;37092 -1;32346 -1;38506 -1;39124 -1;39280 -1;20210 -1;28661 -1;32343 -1;38507 -1;29717 -1;37094 -1;39125 -1;39281 -1;21170 -1;31519 -1;33542 -1;39283 -1;33546 -1;39288 -1;41154 -1;41481 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09750 B11712.219;18280 B11712.229;24870 B11712.174;27479 B11712.205;28656 B11712.175;27481 B11712.222;28657 B11712.176;31377 B11712.206;31518 B11712.177;20208 B11712.230;28658 B11712.182;29712 B11712.209;37092 B11712.183;32346 B11712.224;38506 B11712.184;39124 B11712.210;39280 B11712.185;20210 B11712.231;28661 B11712.190;32343 B11712.213;38507 B11712.191;29717 B11712.226;37094 B11712.192;39125 B11712.214;39281 B11712.193;21170 B11712.232;31519 B11712.198;33542 B11712.217;39283 B11712.199;33546 B11712.228;39288 B11712.200;41154 B11712.218;41481 B11712.201"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09747 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-608313) 67108864, degreeTerms% "09747 1;09749 -1;19020 -1;27466 -1;27763 -1;29700 -1;32129 -1;32333 -1;33306 -1;33530 -1;20208 -1;28658 -1;29712 -1;37092 -1;32346 -1;38506 -1;39124 -1;39280 -1;21092 -1;31378 -1;33317 -1;39127 -1;33321 -1;39132 -1;41122 -1;41151 -1;21170 -1;31519 -1;33542 -1;39283 -1;33546 -1;39288 -1;41154 -1;41481 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09749 B11712.219;19020 B11712.233;27466 B11712.178;27763 B11712.220;29700 B11712.179;32129 B11712.223;32333 B11712.180;33306 B11712.208;33530 B11712.181;20208 B11712.230;28658 B11712.182;29712 B11712.209;37092 B11712.183;32346 B11712.224;38506 B11712.184;39124 B11712.210;39280 B11712.185;21092 B11712.234;31378 B11712.194;33317 B11712.215;39127 B11712.195;33321 B11712.227;39132 B11712.196;41122 B11712.216;41151 B11712.197;21170 B11712.232;31519 B11712.198;33542 B11712.217;39283 B11712.199;33546 B11712.228;39288 B11712.200;41154 B11712.218;41481 B11712.201"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09747 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-107849) 67108864, degreeTerms% "09747 1;09748 -1;19041 -1;27475 -1;32138 -1;32342 -1;27779 -1;29711 -1;33316 -1;33540 -1;20210 -1;28661 -1;32343 -1;38507 -1;29717 -1;37094 -1;39125 -1;39281 -1;21092 -1;31378 -1;33317 -1;39127 -1;33321 -1;39132 -1;41122 -1;41151 -1;21170 -1;31519 -1;33542 -1;39283 -1;33546 -1;39288 -1;41154 -1;41481 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09748 B11712.219;19041 B11712.235;27475 B11712.186;32138 B11712.211;32342 B11712.187;27779 B11712.225;29711 B11712.188;33316 B11712.212;33540 B11712.189;20210 B11712.231;28661 B11712.190;32343 B11712.213;38507 B11712.191;29717 B11712.226;37094 B11712.192;39125 B11712.214;39281 B11712.193;21092 B11712.234;31378 B11712.194;33317 B11712.215;39127 B11712.195;33321 B11712.227;39132 B11712.196;41122 B11712.216;41151 B11712.197;21170 B11712.232;31519 B11712.198;33542 B11712.217;39283 B11712.199;33546 B11712.228;39288 B11712.200;41154 B11712.218;41481 B11712.201"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09754 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-14082225) 67108864, degreeTerms% "09754 1;09757 -1;18281 -1;20209 -1;20211 -1;21172 -1;24872 -1;28660 -2;28662 -2;31521 -2;27480 -1;29714 -1;32344 -1;33543 -1;37096 -2;38508 -1;39284 -2;27477 -1;32345 -1;29715 -1;33545 -1;38510 -1;39289 -2;31380 -1;39133 -1;39128 -1;41155 -1;41482 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09757 B11712.202;18281 B11712.170;20209 B11712.171;20211 B11712.172;21172 B11712.173;24872 B11712.174;28660 B11712.175;28662 B11712.176;31521 B11712.177;27480 B11712.178;29714 B11712.179;32344 B11712.180;33543 B11712.181;28662 B11712.182;37096 B11712.183;38508 B11712.184;39284 B11712.185;27477 B11712.186;32345 B11712.187;29715 B11712.188;33545 B11712.189;28660 B11712.190;38510 B11712.191;37096 B11712.236;39289 B11712.193;31380 B11712.237;39133 B11712.195;39128 B11712.196;41155 B11712.197;31521 B11712.238;39289 B11712.199;39284 B11712.200;41482 B11712.201"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09754 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-5940887) 67108864, degreeTerms% "09754 1;09755 -1;19027 -1;20209 -1;21094 -1;21172 -1;27477 -1;28660 -1;31380 -1;31521 -1;27770 -1;29714 -1;33318 -1;33543 -1;29715 -1;37096 -1;39128 -1;39284 -1;32140 -1;32345 -2;33320 -2;33545 -2;38510 -1;39133 -2;39289 -2;41124 -1;41155 -2;41482 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09755 B11712.202;19027 B11712.203;20209 B11712.171;21094 B11712.204;21172 B11712.173;27477 B11712.205;28660 B11712.175;31380 B11712.206;31521 B11712.177;27770 B11712.207;29714 B11712.179;33318 B11712.208;33543 B11712.181;29715 B11712.209;37096 B11712.183;39128 B11712.210;39284 B11712.185;32140 B11712.211;32345 B11712.187;33320 B11712.212;33545 B11712.189;32345 B11712.213;38510 B11712.191;39133 B11712.214;39289 B11712.193;33320 B11712.215;39133 B11712.195;41124 B11712.216;41155 B11712.197;33545 B11712.217;39289 B11712.199;41155 B11712.239;41482 B11712.201"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09754 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (978493) 67108864, degreeTerms% "09754 1;09756 -1;19042 -1;20211 -1;21094 -1;21172 -1;27480 -1;28662 -1;31380 -1;31521 -1;32139 -1;32344 -2;33318 -2;33543 -2;38508 -1;39128 -2;39284 -2;27770 -1;29715 -1;33320 -1;33545 -1;29714 -1;37096 -1;39133 -1;39289 -1;41124 -1;41155 -2;41482 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09756 B11712.202;19042 B11712.221;20211 B11712.172;21094 B11712.204;21172 B11712.173;27480 B11712.222;28662 B11712.176;31380 B11712.206;31521 B11712.177;32139 B11712.223;32344 B11712.180;33318 B11712.208;33543 B11712.181;32344 B11712.224;38508 B11712.184;39128 B11712.210;39284 B11712.185;27770 B11712.240;29715 B11712.188;33320 B11712.212;33545 B11712.189;29714 B11712.226;37096 B11712.236;39133 B11712.214;39289 B11712.193;33318 B11712.227;39128 B11712.196;41124 B11712.216;41155 B11712.197;33543 B11712.228;39284 B11712.200;41155 B11712.239;41482 B11712.201"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11872
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11888

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09754 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-14082225) 67108864, degreeTerms% "09754 1;09757 -1;18281 -1;24872 -1;27477 -1;28660 -2;27480 -1;28662 -2;31380 -1;31521 -2;20211 -1;29715 -1;37096 -2;32344 -1;38508 -1;39128 -1;39284 -2;20209 -1;32345 -1;38510 -1;29714 -1;39133 -1;39289 -2;21172 -1;33545 -1;33543 -1;41155 -1;41482 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09757 B11712.202;18281 B11712.170;20209 B11712.171;20211 B11712.172;21172 B11712.173;24872 B11712.174;28660 B11712.175;28662 B11712.176;31521 B11712.177;27480 B11712.178;29714 B11712.179;32344 B11712.180;33543 B11712.181;28662 B11712.182;37096 B11712.183;38508 B11712.184;39284 B11712.185;27477 B11712.186;32345 B11712.187;29715 B11712.188;33545 B11712.189;28660 B11712.190;38510 B11712.191;37096 B11712.236;39289 B11712.193;31380 B11712.237;39133 B11712.195;39128 B11712.196;41155 B11712.197;31521 B11712.238;39289 B11712.199;39284 B11712.200;41482 B11712.201"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09754 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (978493) 67108864, degreeTerms% "09754 1;09756 -1;19042 -1;27480 -1;27770 -1;29714 -1;32139 -1;32344 -2;33318 -2;33543 -2;20211 -1;28662 -1;29715 -1;37096 -1;38508 -1;39128 -2;39284 -2;21094 -1;31380 -1;33320 -1;39133 -1;41124 -1;41155 -2;21172 -1;31521 -1;33545 -1;39289 -1;41482 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09756 B11712.202;19042 B11712.221;20211 B11712.172;21094 B11712.204;21172 B11712.173;27480 B11712.222;28662 B11712.176;31380 B11712.206;31521 B11712.177;32139 B11712.223;32344 B11712.180;33318 B11712.208;33543 B11712.181;32344 B11712.224;38508 B11712.184;39128 B11712.210;39284 B11712.185;27770 B11712.240;29715 B11712.188;33320 B11712.212;33545 B11712.189;29714 B11712.226;37096 B11712.236;39133 B11712.214;39289 B11712.193;33318 B11712.227;39128 B11712.196;41124 B11712.216;41155 B11712.197;33543 B11712.228;39284 B11712.200;41155 B11712.239;41482 B11712.201"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09754 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-5940887) 67108864, degreeTerms% "09754 1;09755 -1;19027 -1;27477 -1;32140 -1;32345 -2;27770 -1;29715 -1;33320 -2;33545 -2;20209 -1;28660 -1;38510 -1;29714 -1;37096 -1;39133 -2;39289 -2;21094 -1;31380 -1;33318 -1;39128 -1;41124 -1;41155 -2;21172 -1;31521 -1;33543 -1;39284 -1;41482 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09755 B11712.202;19027 B11712.203;20209 B11712.171;21094 B11712.204;21172 B11712.173;27477 B11712.205;28660 B11712.175;31380 B11712.206;31521 B11712.177;27770 B11712.207;29714 B11712.179;33318 B11712.208;33543 B11712.181;29715 B11712.209;37096 B11712.183;39128 B11712.210;39284 B11712.185;32140 B11712.211;32345 B11712.187;33320 B11712.212;33545 B11712.189;32345 B11712.213;38510 B11712.191;39133 B11712.214;39289 B11712.193;33320 B11712.215;39133 B11712.195;41124 B11712.216;41155 B11712.197;33545 B11712.217;39289 B11712.199;41155 B11712.239;41482 B11712.201"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09758 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2795059) 67108864, degreeTerms% "09758 1;09764 -1;18282 -1;20212 -1;20218 -1;21173 -1;24873 -1;28673 -1;28681 -1;31523 -1;27465 -1;29699 -1;32331 -1;33529 -1;28688 -1;37097 -1;38511 -1;39290 -1;27482 -1;32348 -1;29726 -1;33548 -1;28703 -1;38519 -1;37115 -1;39300 -1;31391 -1;39161 -1;39186 -1;41156 -1;31530 -1;39317 -1;39342 -1;41483 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09764 B11712.219;18282 B11712.170;20212 B11712.171;20218 B11712.172;21173 B11712.173;24873 B11712.174;28673 B11712.175;28681 B11712.176;31523 B11712.177;27465 B11712.178;29699 B11712.179;32331 B11712.180;33529 B11712.181;28688 B11712.182;37097 B11712.183;38511 B11712.184;39290 B11712.185;27482 B11712.186;32348 B11712.187;29726 B11712.188;33548 B11712.189;28703 B11712.190;38519 B11712.191;37115 B11712.192;39300 B11712.193;31391 B11712.194;39161 B11712.195;39186 B11712.196;41156 B11712.197;31530 B11712.198;39317 B11712.199;39342 B11712.200;41483 B11712.201"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09758 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (2107895) 67108864, degreeTerms% "09758 1;09763 -1;19043 -1;20212 -1;21095 -1;21173 -1;27504 -1;28673 -1;31382 -1;31523 -1;27757 -1;29699 -1;33305 -1;33529 -1;29733 -1;37097 -1;39134 -1;39290 -1;32142 -1;32348 -1;33323 -1;33548 -1;32354 -1;38519 -1;39144 -1;39300 -1;33315 -1;39161 -1;41125 -1;41156 -1;33563 -1;39317 -1;41180 -1;41483 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09763 B11712.219;19043 B11712.203;20212 B11712.171;21095 B11712.204;21173 B11712.173;27504 B11712.205;28673 B11712.175;31382 B11712.206;31523 B11712.177;27757 B11712.220;29699 B11712.179;33305 B11712.208;33529 B11712.181;29733 B11712.209;37097 B11712.183;39134 B11712.210;39290 B11712.185;32142 B11712.211;32348 B11712.187;33323 B11712.212;33548 B11712.189;32354 B11712.213;38519 B11712.191;39144 B11712.214;39300 B11712.193;33315 B11712.241;39161 B11712.195;41125 B11712.216;41156 B11712.197;33563 B11712.217;39317 B11712.199;41180 B11712.218;41483 B11712.201"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09758 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3088473) 33554432, degreeTerms% "09758 1;09762 -1;19047 -1;20218 -1;21095 -1;21173 -1;27509 -1;28681 -1;31382 -1;31523 -1;32128 -1;32331 -1;33305 -1;33529 -1;32367 -1;38511 -1;39134 -1;39290 -1;27780 -1;29726 -1;33323 -1;33548 -1;29753 -1;37115 -1;39144 -1;39300 -1;33333 -1;39186 -1;41125 -1;41156 -1;33581 -1;39342 -1;41180 -1;41483 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09762 B11712.219;19047 B11712.221;20218 B11712.172;21095 B11712.204;21173 B11712.173;27509 B11712.222;28681 B11712.176;31382 B11712.206;31523 B11712.177;32128 B11712.223;32331 B11712.180;33305 B11712.208;33529 B11712.181;32367 B11712.224;38511 B11712.184;39134 B11712.210;39290 B11712.185;27780 B11712.225;29726 B11712.188;33323 B11712.212;33548 B11712.189;29753 B11712.226;37115 B11712.192;39144 B11712.214;39300 B11712.193;33333 B11712.227;39186 B11712.196;41125 B11712.216;41156 B11712.197;33581 B11712.228;39342 B11712.200;41180 B11712.218;41483 B11712.201"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09758 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-983897) 33554432, degreeTerms% "09758 1;09761 -1;18292 -1;24873 -1;27504 -1;28673 -1;27509 -1;28681 -1;31382 -1;31523 -1;20225 -1;28688 -1;29733 -1;37097 -1;32367 -1;38511 -1;39134 -1;39290 -1;20233 -1;28703 -1;32354 -1;38519 -1;29753 -1;37115 -1;39144 -1;39300 -1;21179 -1;31530 -1;33563 -1;39317 -1;33581 -1;39342 -1;41180 -1;41483 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09761 B11712.219;18292 B11712.229;24873 B11712.174;27504 B11712.205;28673 B11712.175;27509 B11712.222;28681 B11712.176;31382 B11712.206;31523 B11712.177;20225 B11712.230;28688 B11712.182;29733 B11712.209;37097 B11712.183;32367 B11712.224;38511 B11712.184;39134 B11712.210;39290 B11712.185;20233 B11712.231;28703 B11712.190;32354 B11712.213;38519 B11712.191;29753 B11712.226;37115 B11712.192;39144 B11712.214;39300 B11712.193;21179 B11712.232;31530 B11712.198;33563 B11712.217;39317 B11712.199;33581 B11712.228;39342 B11712.200;41180 B11712.218;41483 B11712.201"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09758 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1739511) 67108864, degreeTerms% "09758 1;09760 -1;19017 -1;27465 -1;27757 -1;29699 -1;32128 -1;32331 -1;33305 -1;33529 -1;20225 -1;28688 -1;29733 -1;37097 -1;32367 -1;38511 -1;39134 -1;39290 -1;21090 -1;31391 -1;33315 -1;39161 -1;33333 -1;39186 -1;41125 -1;41156 -1;21179 -1;31530 -1;33563 -1;39317 -1;33581 -1;39342 -1;41180 -1;41483 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09760 B11712.219;19017 B11712.233;27465 B11712.178;27757 B11712.220;29699 B11712.179;32128 B11712.223;32331 B11712.180;33305 B11712.208;33529 B11712.181;20225 B11712.230;28688 B11712.182;29733 B11712.209;37097 B11712.183;32367 B11712.224;38511 B11712.184;39134 B11712.210;39290 B11712.185;21090 B11712.242;31391 B11712.194;33315 B11712.241;39161 B11712.195;33333 B11712.227;39186 B11712.196;41125 B11712.216;41156 B11712.197;21179 B11712.232;31530 B11712.198;33563 B11712.217;39317 B11712.199;33581 B11712.228;39342 B11712.200;41180 B11712.218;41483 B11712.201"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09758 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-358495) 16777216, degreeTerms% "09758 1;09759 -1;19050 -1;27482 -1;32142 -1;32348 -1;27780 -1;29726 -1;33323 -1;33548 -1;20233 -1;28703 -1;32354 -1;38519 -1;29753 -1;37115 -1;39144 -1;39300 -1;21090 -1;31391 -1;33315 -1;39161 -1;33333 -1;39186 -1;41125 -1;41156 -1;21179 -1;31530 -1;33563 -1;39317 -1;33581 -1;39342 -1;41180 -1;41483 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09759 B11712.219;19050 B11712.235;27482 B11712.186;32142 B11712.211;32348 B11712.187;27780 B11712.225;29726 B11712.188;33323 B11712.212;33548 B11712.189;20233 B11712.231;28703 B11712.190;32354 B11712.213;38519 B11712.191;29753 B11712.226;37115 B11712.192;39144 B11712.214;39300 B11712.193;21090 B11712.242;31391 B11712.194;33315 B11712.241;39161 B11712.195;33333 B11712.227;39186 B11712.196;41125 B11712.216;41156 B11712.197;21179 B11712.232;31530 B11712.198;33563 B11712.217;39317 B11712.199;33581 B11712.228;39342 B11712.200;41180 B11712.218;41483 B11712.201"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09765 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-4714101) 67108864, degreeTerms% "09765 1;09769 -1;18283 -1;20213 -2;21174 -1;24874 -1;28674 -2;31524 -1;27467 -2;29702 -2;32334 -2;33531 -2;28691 -2;37099 -2;38512 -2;39291 -2;31394 -1;39166 -2;41157 -1;31533 -1;39322 -2;41484 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09769 B11712.219;18283 B11712.170;20213 B11712.171;20213 B11712.172;21174 B11712.173;24874 B11712.174;28674 B11712.175;28674 B11712.176;31524 B11712.177;27467 B11712.178;29702 B11712.179;32334 B11712.180;33531 B11712.181;28691 B11712.182;37099 B11712.183;38512 B11712.184;39291 B11712.185;27467 B11712.186;32334 B11712.187;29702 B11712.188;33531 B11712.189;28691 B11712.190;38512 B11712.191;37099 B11712.192;39291 B11712.193;31394 B11712.194;39166 B11712.195;39166 B11712.196;41157 B11712.197;31533 B11712.198;39322 B11712.199;39322 B11712.200;41484 B11712.201"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09765 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (6249) 67108864, degreeTerms% "09765 1;09768 -1;19044 -1;20213 -1;21096 -1;21174 -1;27506 -1;28674 -1;31383 -1;31524 -1;27765 -1;29702 -1;33307 -2;33531 -2;29738 -1;37099 -1;39135 -2;39291 -2;32130 -1;32334 -1;32357 -1;38512 -1;33321 -1;39166 -1;41126 -1;41157 -1;33567 -1;39322 -1;41182 -1;41484 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09768 B11712.243;19044 B11712.203;20213 B11712.171;21096 B11712.204;21174 B11712.173;27506 B11712.205;28674 B11712.175;31383 B11712.206;31524 B11712.177;27765 B11712.220;29702 B11712.179;33307 B11712.208;33531 B11712.181;29738 B11712.209;37099 B11712.183;39135 B11712.210;39291 B11712.185;32130 B11712.211;32334 B11712.187;33307 B11712.212;33531 B11712.189;32357 B11712.213;38512 B11712.191;39135 B11712.214;39291 B11712.193;33321 B11712.241;39166 B11712.195;41126 B11712.216;41157 B11712.197;33567 B11712.217;39322 B11712.199;41182 B11712.218;41484 B11712.201"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09765 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (6249) 67108864, degreeTerms% "09765 1;09768 -1;19044 -1;20213 -1;21096 -1;21174 -1;27506 -1;28674 -1;31383 -1;31524 -1;32130 -1;32334 -1;33307 -2;33531 -2;32357 -1;38512 -1;39135 -2;39291 -2;27765 -1;29702 -1;29738 -1;37099 -1;33321 -1;39166 -1;41126 -1;41157 -1;33567 -1;39322 -1;41182 -1;41484 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09768 B11712.243;19044 B11712.203;20213 B11712.171;21096 B11712.204;21174 B11712.173;27506 B11712.205;28674 B11712.175;31383 B11712.206;31524 B11712.177;27765 B11712.220;29702 B11712.179;33307 B11712.208;33531 B11712.181;29738 B11712.209;37099 B11712.183;39135 B11712.210;39291 B11712.185;32130 B11712.211;32334 B11712.187;33307 B11712.212;33531 B11712.189;32357 B11712.213;38512 B11712.191;39135 B11712.214;39291 B11712.193;33321 B11712.241;39166 B11712.195;41126 B11712.216;41157 B11712.197;33567 B11712.217;39322 B11712.199;41182 B11712.218;41484 B11712.201"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09765 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-246301) 67108864, degreeTerms% "09765 1;09767 -1;18294 -1;24874 -1;27506 -2;28674 -2;31383 -1;31524 -1;20227 -2;28691 -2;29738 -2;37099 -2;32357 -2;38512 -2;39135 -2;39291 -2;21182 -1;31533 -1;33567 -2;39322 -2;41182 -1;41484 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09767 B11712.219;18294 B11712.229;24874 B11712.174;27506 B11712.205;28674 B11712.175;27506 B11712.222;28674 B11712.176;31383 B11712.206;31524 B11712.177;20227 B11712.230;28691 B11712.182;29738 B11712.209;37099 B11712.183;32357 B11712.224;38512 B11712.184;39135 B11712.210;39291 B11712.185;20227 B11712.231;28691 B11712.190;32357 B11712.213;38512 B11712.191;29738 B11712.226;37099 B11712.192;39135 B11712.214;39291 B11712.193;21182 B11712.232;31533 B11712.198;33567 B11712.217;39322 B11712.199;33567 B11712.228;39322 B11712.200;41182 B11712.218;41484 B11712.201"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09765 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (102697) 8388608, degreeTerms% "09765 1;09766 -1;19023 -1;27467 -1;27765 -1;29702 -1;32130 -1;32334 -1;33307 -1;33531 -1;20227 -1;28691 -1;29738 -1;37099 -1;32357 -1;38512 -1;39135 -1;39291 -1;21092 -1;31394 -1;33321 -2;39166 -2;41126 -1;41157 -1;21182 -1;31533 -1;33567 -2;39322 -2;41182 -1;41484 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09766 B11712.243;19023 B11712.233;27467 B11712.178;27765 B11712.220;29702 B11712.179;32130 B11712.223;32334 B11712.180;33307 B11712.208;33531 B11712.181;20227 B11712.230;28691 B11712.182;29738 B11712.209;37099 B11712.183;32357 B11712.224;38512 B11712.184;39135 B11712.210;39291 B11712.185;21092 B11712.244;31394 B11712.194;33321 B11712.241;39166 B11712.195;33321 B11712.245;39166 B11712.196;41126 B11712.216;41157 B11712.197;21182 B11712.232;31533 B11712.198;33567 B11712.217;39322 B11712.199;33567 B11712.228;39322 B11712.200;41182 B11712.218;41484 B11712.201"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09765 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (102697) 8388608, degreeTerms% "09765 1;09766 -1;19023 -1;27467 -1;32130 -1;32334 -1;27765 -1;29702 -1;33307 -1;33531 -1;20227 -1;28691 -1;32357 -1;38512 -1;29738 -1;37099 -1;39135 -1;39291 -1;21092 -1;31394 -1;33321 -2;39166 -2;41126 -1;41157 -1;21182 -1;31533 -1;33567 -2;39322 -2;41182 -1;41484 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09766 B11712.243;19023 B11712.233;27467 B11712.178;27765 B11712.220;29702 B11712.179;32130 B11712.223;32334 B11712.180;33307 B11712.208;33531 B11712.181;20227 B11712.230;28691 B11712.182;29738 B11712.209;37099 B11712.183;32357 B11712.224;38512 B11712.184;39135 B11712.210;39291 B11712.185;21092 B11712.244;31394 B11712.194;33321 B11712.241;39166 B11712.195;33321 B11712.245;39166 B11712.196;41126 B11712.216;41157 B11712.197;21182 B11712.232;31533 B11712.198;33567 B11712.217;39322 B11712.199;33567 B11712.228;39322 B11712.200;41182 B11712.218;41484 B11712.201"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09770 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2469247) 33554432, degreeTerms% "09770 1;09773 -1;18285 -1;20214 -1;20223 -1;21175 -1;24876 -1;28675 -2;28685 -2;31525 -2;27471 -1;29703 -1;32335 -1;33533 -1;37100 -1;38513 -2;39293 -2;27488 -1;32352 -1;29732 -1;33554 -1;37118 -1;39307 -2;31384 -1;39137 -1;39151 -1;41162 -1;41485 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09773 B11712.169;18285 B11712.170;20214 B11712.171;20223 B11712.172;21175 B11712.173;24876 B11712.174;28675 B11712.175;28685 B11712.176;31525 B11712.177;27471 B11712.178;29703 B11712.179;32335 B11712.180;33533 B11712.181;28675 B11712.182;37100 B11712.183;38513 B11712.184;39293 B11712.185;27488 B11712.186;32352 B11712.187;29732 B11712.188;33554 B11712.189;28685 B11712.190;38513 B11712.246;37118 B11712.192;39307 B11712.193;31384 B11712.194;39137 B11712.195;39151 B11712.196;41162 B11712.197;31525 B11712.198;39293 B11712.199;39307 B11712.200;41485 B11712.201"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11888
end
