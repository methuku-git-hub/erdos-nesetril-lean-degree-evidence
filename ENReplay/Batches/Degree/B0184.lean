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

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows11776

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09631 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3604643) 67108864, degreeTerms% "09631 1;09632 -1;25744 -1;27566 -1;28328 -1;31675 -1;27324 -1;29176 -1;29245 -1;31813 -1;32619 -1;35048 -1;38299 -1;38406 -1;37231 -1;37340 -1;38919 -1;39058 -1;37049 -1;38804 -1;37258 -1;38963 -1;37291 -1;39000 -1;37554 -1;39834 -1;41138 -1;41169 -1;41231 -1;41322 -1;41237 -1;41328 -1;41387 -1;41444 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09632 B11712.83;25744 B11712.146;27566 B11712.100;28328 B11712.124;31675 B11712.101;27324 B11712.136;29176 B11712.102;29245 B11712.125;31813 B11712.103;32619 B11712.142;35048 B11712.104;38299 B11712.126;38406 B11712.105;37231 B11712.150;37340 B11712.106;38919 B11712.127;39058 B11712.107;37049 B11712.145;38804 B11712.108;37258 B11712.128;38963 B11712.109;37291 B11712.138;39000 B11712.110;37554 B11712.129;39834 B11712.111;41138 B11712.143;41169 B11712.112;41231 B11712.130;41322 B11712.113;41237 B11712.139;41328 B11712.114;41387 B11712.131;41444 B11712.115"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09638 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (314419) 67108864, degreeTerms% "09638 1;09644 -1;18257 -1;20170 -1;20179 -1;21137 -1;24991 -1;28593 -1;28606 -1;31479 -1;27560 -1;29139 -1;31651 -1;31771 -1;35056 -1;37322 -1;38399 -1;39038 -1;27581 -1;31678 -1;29180 -1;31817 -1;35069 -1;38411 -1;37347 -1;39066 -1;38798 -1;38957 -1;38998 -1;39827 -1;41170 -1;41323 -1;41332 -1;41445 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09644 B11712.83;18257 B11712.84;20170 B11712.85;20179 B11712.86;21137 B11712.87;24991 B11712.88;28593 B11712.89;28606 B11712.90;31479 B11712.91;27560 B11712.92;29139 B11712.93;31651 B11712.94;31771 B11712.95;35056 B11712.96;37322 B11712.97;38399 B11712.98;39038 B11712.99;27581 B11712.100;31678 B11712.101;29180 B11712.102;31817 B11712.103;35069 B11712.104;38411 B11712.105;37347 B11712.106;39066 B11712.107;38798 B11712.108;38957 B11712.109;38998 B11712.110;39827 B11712.111;41170 B11712.112;41323 B11712.113;41332 B11712.114;41445 B11712.115"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09638 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1850127) 67108864, degreeTerms% "09638 1;09643 -1;18634 -1;20170 -1;20416 -1;21137 -1;28282 -1;28593 -1;31353 -1;31479 -1;27303 -1;29139 -1;29206 -1;31771 -1;37226 -1;37322 -1;38913 -1;39038 -1;28324 -1;31678 -1;29244 -1;31817 -1;38304 -1;38411 -1;38927 -1;39066 -1;37253 -1;38957 -1;37548 -1;39827 -1;41232 -1;41323 -1;41388 -1;41445 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09643 B11712.83;18634 B11712.116;20170 B11712.85;20416 B11712.117;21137 B11712.87;28282 B11712.151;28593 B11712.89;31353 B11712.119;31479 B11712.91;27303 B11712.149;29139 B11712.93;29206 B11712.121;31771 B11712.95;37226 B11712.152;37322 B11712.97;38913 B11712.153;39038 B11712.99;28324 B11712.124;31678 B11712.101;29244 B11712.125;31817 B11712.103;38304 B11712.126;38411 B11712.105;38927 B11712.127;39066 B11712.107;37253 B11712.128;38957 B11712.109;37548 B11712.129;39827 B11712.111;41232 B11712.130;41323 B11712.113;41388 B11712.131;41445 B11712.115"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09638 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1973835) 67108864, degreeTerms% "09638 1;09642 -1;18667 -1;20179 -1;20416 -1;21137 -1;28293 -1;28606 -1;31353 -1;31479 -1;28348 -1;31651 -1;29206 -1;31771 -1;38291 -1;38399 -1;38913 -1;39038 -1;27327 -1;29180 -1;29244 -1;31817 -1;37238 -1;37347 -1;38927 -1;39066 -1;37290 -1;38998 -1;37548 -1;39827 -1;41241 -1;41332 -1;41388 -1;41445 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09642 B11712.83;18667 B11712.132;20179 B11712.86;20416 B11712.117;21137 B11712.87;28293 B11712.133;28606 B11712.90;31353 B11712.119;31479 B11712.91;28348 B11712.134;31651 B11712.94;29206 B11712.121;31771 B11712.95;38291 B11712.135;38399 B11712.98;38913 B11712.153;39038 B11712.99;27327 B11712.136;29180 B11712.102;29244 B11712.125;31817 B11712.103;37238 B11712.137;37347 B11712.106;38927 B11712.127;39066 B11712.107;37290 B11712.138;38998 B11712.110;37548 B11712.129;39827 B11712.111;41241 B11712.139;41332 B11712.114;41388 B11712.131;41445 B11712.115"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09638 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-594383) 33554432, degreeTerms% "09638 1;09641 -1;24215 -1;24991 -1;28282 -1;28593 -1;28293 -1;28606 -1;31353 -1;31479 -1;32593 -1;35056 -1;37226 -1;37322 -1;38291 -1;38399 -1;38913 -1;39038 -1;32604 -1;35069 -1;38304 -1;38411 -1;37238 -1;37347 -1;38927 -1;39066 -1;41129 -1;41170 -1;41232 -1;41323 -1;41241 -1;41332 -1;41388 -1;41445 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09641 B11712.83;24215 B11712.140;24991 B11712.88;28282 B11712.151;28593 B11712.89;28293 B11712.133;28606 B11712.90;31353 B11712.119;31479 B11712.91;32593 B11712.141;35056 B11712.96;37226 B11712.152;37322 B11712.97;38291 B11712.135;38399 B11712.98;38913 B11712.153;39038 B11712.99;32604 B11712.142;35069 B11712.104;38304 B11712.126;38411 B11712.105;37238 B11712.137;37347 B11712.106;38927 B11712.127;39066 B11712.107;41129 B11712.154;41170 B11712.112;41232 B11712.130;41323 B11712.113;41241 B11712.139;41332 B11712.114;41388 B11712.131;41445 B11712.115"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09638 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-932563) 67108864, degreeTerms% "09638 1;09640 -1;25763 -1;27560 -1;27303 -1;29139 -1;28348 -1;31651 -1;29206 -1;31771 -1;32593 -1;35056 -1;37226 -1;37322 -1;38291 -1;38399 -1;38913 -1;39038 -1;37044 -1;38798 -1;37253 -1;38957 -1;37290 -1;38998 -1;37548 -1;39827 -1;41129 -1;41170 -1;41232 -1;41323 -1;41241 -1;41332 -1;41388 -1;41445 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09640 B11712.83;25763 B11712.144;27560 B11712.92;27303 B11712.149;29139 B11712.93;28348 B11712.134;31651 B11712.94;29206 B11712.121;31771 B11712.95;32593 B11712.141;35056 B11712.96;37226 B11712.152;37322 B11712.97;38291 B11712.135;38399 B11712.98;38913 B11712.153;39038 B11712.99;37044 B11712.145;38798 B11712.108;37253 B11712.128;38957 B11712.109;37290 B11712.138;38998 B11712.110;37548 B11712.129;39827 B11712.111;41129 B11712.154;41170 B11712.112;41232 B11712.130;41323 B11712.113;41241 B11712.139;41332 B11712.114;41388 B11712.131;41445 B11712.115"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09638 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-843877) 33554432, degreeTerms% "09638 1;09639 -1;25779 -1;27581 -1;28324 -1;31678 -1;27327 -1;29180 -1;29244 -1;31817 -1;32604 -1;35069 -1;38304 -1;38411 -1;37238 -1;37347 -1;38927 -1;39066 -1;37044 -1;38798 -1;37253 -1;38957 -1;37290 -1;38998 -1;37548 -1;39827 -1;41129 -1;41170 -1;41232 -1;41323 -1;41241 -1;41332 -1;41388 -1;41445 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09639 B11712.83;25779 B11712.146;27581 B11712.100;28324 B11712.124;31678 B11712.101;27327 B11712.136;29180 B11712.102;29244 B11712.125;31817 B11712.103;32604 B11712.142;35069 B11712.104;38304 B11712.126;38411 B11712.105;37238 B11712.137;37347 B11712.106;38927 B11712.127;39066 B11712.107;37044 B11712.145;38798 B11712.108;37253 B11712.128;38957 B11712.109;37290 B11712.138;38998 B11712.110;37548 B11712.129;39827 B11712.111;41129 B11712.154;41170 B11712.112;41232 B11712.130;41323 B11712.113;41241 B11712.139;41332 B11712.114;41388 B11712.131;41445 B11712.115"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09645 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-325301) 33554432, degreeTerms% "09645 1;09651 -1;18258 -1;20171 -1;20180 -1;21138 -1;24994 -1;28595 -1;28607 -1;31480 -1;27561 -1;29140 -1;31652 -1;31772 -1;35059 -1;37323 -1;38400 -1;39039 -1;27579 -1;31677 -1;29179 -1;31816 -1;35071 -1;38412 -1;37348 -1;39067 -1;38797 -1;38956 -1;38997 -1;39826 -1;41171 -1;41324 -1;41333 -1;41446 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09651 B11712.83;18258 B11712.84;20171 B11712.85;20180 B11712.86;21138 B11712.87;24994 B11712.88;28595 B11712.89;28607 B11712.90;31480 B11712.91;27561 B11712.92;29140 B11712.93;31652 B11712.94;31772 B11712.95;35059 B11712.96;37323 B11712.97;38400 B11712.98;39039 B11712.99;27579 B11712.100;31677 B11712.101;29179 B11712.102;31816 B11712.103;35071 B11712.104;38412 B11712.105;37348 B11712.106;39067 B11712.107;38797 B11712.108;38956 B11712.109;38997 B11712.110;39826 B11712.111;41171 B11712.112;41324 B11712.113;41333 B11712.114;41446 B11712.115"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09645 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-516857) 33554432, degreeTerms% "09645 1;09650 -1;18635 -1;20171 -1;20415 -1;21138 -1;28284 -1;28595 -1;31354 -1;31480 -1;27304 -1;29140 -1;29205 -1;31772 -1;37227 -1;37323 -1;38914 -1;39039 -1;28313 -1;31677 -1;29242 -1;31816 -1;38305 -1;38412 -1;38928 -1;39067 -1;37252 -1;38956 -1;37547 -1;39826 -1;41233 -1;41324 -1;41389 -1;41446 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09650 B11712.83;18635 B11712.116;20171 B11712.85;20415 B11712.117;21138 B11712.87;28284 B11712.151;28595 B11712.89;31354 B11712.119;31480 B11712.91;27304 B11712.120;29140 B11712.93;29205 B11712.121;31772 B11712.95;37227 B11712.152;37323 B11712.97;38914 B11712.153;39039 B11712.99;28313 B11712.124;31677 B11712.101;29242 B11712.125;31816 B11712.103;38305 B11712.126;38412 B11712.105;38928 B11712.127;39067 B11712.107;37252 B11712.128;38956 B11712.109;37547 B11712.129;39826 B11712.111;41233 B11712.130;41324 B11712.113;41389 B11712.131;41446 B11712.115"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09645 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-227191) 33554432, degreeTerms% "09645 1;09649 -1;18666 -1;20180 -1;20415 -1;21138 -1;28294 -1;28607 -1;31354 -1;31480 -1;28347 -1;31652 -1;29205 -1;31772 -1;38292 -1;38400 -1;38914 -1;39039 -1;27326 -1;29179 -1;29242 -1;31816 -1;37239 -1;37348 -1;38928 -1;39067 -1;37289 -1;38997 -1;37547 -1;39826 -1;41242 -1;41333 -1;41389 -1;41446 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09649 B11712.83;18666 B11712.132;20180 B11712.86;20415 B11712.117;21138 B11712.87;28294 B11712.133;28607 B11712.90;31354 B11712.119;31480 B11712.91;28347 B11712.134;31652 B11712.94;29205 B11712.121;31772 B11712.95;38292 B11712.135;38400 B11712.98;38914 B11712.153;39039 B11712.99;27326 B11712.136;29179 B11712.102;29242 B11712.125;31816 B11712.103;37239 B11712.137;37348 B11712.106;38928 B11712.127;39067 B11712.107;37289 B11712.138;38997 B11712.110;37547 B11712.129;39826 B11712.111;41242 B11712.139;41333 B11712.114;41389 B11712.131;41446 B11712.115"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09645 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1560397) 67108864, degreeTerms% "09645 1;09648 -1;24229 -1;24994 -1;28284 -1;28595 -1;28294 -1;28607 -1;31354 -1;31480 -1;32635 -1;35059 -1;37227 -1;37323 -1;38292 -1;38400 -1;38914 -1;39039 -1;32625 -1;35071 -1;38305 -1;38412 -1;37239 -1;37348 -1;38928 -1;39067 -1;41139 -1;41171 -1;41233 -1;41324 -1;41242 -1;41333 -1;41389 -1;41446 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09648 B11712.83;24229 B11712.140;24994 B11712.88;28284 B11712.151;28595 B11712.89;28294 B11712.133;28607 B11712.90;31354 B11712.119;31480 B11712.91;32635 B11712.141;35059 B11712.96;37227 B11712.152;37323 B11712.97;38292 B11712.135;38400 B11712.98;38914 B11712.153;39039 B11712.99;32625 B11712.142;35071 B11712.104;38305 B11712.126;38412 B11712.105;37239 B11712.137;37348 B11712.106;38928 B11712.127;39067 B11712.107;41139 B11712.143;41171 B11712.112;41233 B11712.130;41324 B11712.113;41242 B11712.139;41333 B11712.114;41389 B11712.131;41446 B11712.115"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09645 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1603731) 67108864, degreeTerms% "09645 1;09647 -1;25764 -1;27561 -1;27304 -1;29140 -1;28347 -1;31652 -1;29205 -1;31772 -1;32635 -1;35059 -1;37227 -1;37323 -1;38292 -1;38400 -1;38914 -1;39039 -1;37038 -1;38797 -1;37252 -1;38956 -1;37289 -1;38997 -1;37547 -1;39826 -1;41139 -1;41171 -1;41233 -1;41324 -1;41242 -1;41333 -1;41389 -1;41446 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09647 B11712.83;25764 B11712.144;27561 B11712.92;27304 B11712.120;29140 B11712.93;28347 B11712.134;31652 B11712.94;29205 B11712.121;31772 B11712.95;32635 B11712.141;35059 B11712.96;37227 B11712.152;37323 B11712.97;38292 B11712.135;38400 B11712.98;38914 B11712.153;39039 B11712.99;37038 B11712.145;38797 B11712.108;37252 B11712.128;38956 B11712.109;37289 B11712.138;38997 B11712.110;37547 B11712.129;39826 B11712.111;41139 B11712.143;41171 B11712.112;41233 B11712.130;41324 B11712.113;41242 B11712.139;41333 B11712.114;41389 B11712.131;41446 B11712.115"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09645 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-52531) 2097152, degreeTerms% "09645 1;09646 -1;25752 -1;27579 -1;28313 -1;31677 -1;27326 -1;29179 -1;29242 -1;31816 -1;32625 -1;35071 -1;38305 -1;38412 -1;37239 -1;37348 -1;38928 -1;39067 -1;37038 -1;38797 -1;37252 -1;38956 -1;37289 -1;38997 -1;37547 -1;39826 -1;41139 -1;41171 -1;41233 -1;41324 -1;41242 -1;41333 -1;41389 -1;41446 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09646 B11712.83;25752 B11712.146;27579 B11712.100;28313 B11712.124;31677 B11712.101;27326 B11712.136;29179 B11712.102;29242 B11712.125;31816 B11712.103;32625 B11712.142;35071 B11712.104;38305 B11712.126;38412 B11712.105;37239 B11712.137;37348 B11712.106;38928 B11712.127;39067 B11712.107;37038 B11712.145;38797 B11712.108;37252 B11712.128;38956 B11712.109;37289 B11712.138;38997 B11712.110;37547 B11712.129;39826 B11712.111;41139 B11712.143;41171 B11712.112;41233 B11712.130;41324 B11712.113;41242 B11712.139;41333 B11712.114;41389 B11712.131;41446 B11712.115"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09652 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (1424437) 67108864, degreeTerms% "09652 1;09658 -1;18259 -1;20172 -1;20177 -1;21140 -1;24992 -1;28596 -1;28603 -1;31482 -1;27564 -1;29146 -1;31657 -1;31779 -1;35057 -1;37326 -1;38402 -1;39043 -1;27577 -1;31661 -1;29160 -1;31794 -1;35068 -1;38408 -1;37343 -1;39061 -1;38801 -1;38960 -1;38988 -1;39831 -1;41172 -1;41325 -1;41330 -1;41447 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09658 B11712.83;18259 B11712.84;20172 B11712.85;20177 B11712.86;21140 B11712.87;24992 B11712.88;28596 B11712.89;28603 B11712.90;31482 B11712.91;27564 B11712.92;29146 B11712.93;31657 B11712.94;31779 B11712.95;35057 B11712.96;37326 B11712.97;38402 B11712.98;39043 B11712.99;27577 B11712.100;31661 B11712.101;29160 B11712.102;31794 B11712.103;35068 B11712.104;38408 B11712.105;37343 B11712.106;39061 B11712.107;38801 B11712.108;38960 B11712.109;38988 B11712.110;39831 B11712.111;41172 B11712.112;41325 B11712.113;41330 B11712.114;41447 B11712.115"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09652 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (132525) 16777216, degreeTerms% "09652 1;09657 -1;18641 -1;20172 -1;20419 -1;21140 -1;28285 -1;28596 -1;31355 -1;31482 -1;27308 -1;29146 -1;29210 -1;31779 -1;37229 -1;37326 -1;38917 -1;39043 -1;28327 -1;31661 -1;29234 -1;31794 -1;38301 -1;38408 -1;38922 -1;39061 -1;37256 -1;38960 -1;37552 -1;39831 -1;41234 -1;41325 -1;41390 -1;41447 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09657 B11712.83;18641 B11712.116;20172 B11712.85;20419 B11712.117;21140 B11712.87;28285 B11712.118;28596 B11712.89;31355 B11712.119;31482 B11712.91;27308 B11712.120;29146 B11712.93;29210 B11712.121;31779 B11712.95;37229 B11712.122;37326 B11712.97;38917 B11712.153;39043 B11712.99;28327 B11712.124;31661 B11712.101;29234 B11712.125;31794 B11712.103;38301 B11712.126;38408 B11712.105;38922 B11712.127;39061 B11712.107;37256 B11712.128;38960 B11712.109;37552 B11712.129;39831 B11712.111;41234 B11712.130;41325 B11712.113;41390 B11712.131;41447 B11712.115"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09652 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (33807) 2097152, degreeTerms% "09652 1;09656 -1;18645 -1;20177 -1;20419 -1;21140 -1;28290 -1;28603 -1;31355 -1;31482 -1;28340 -1;31657 -1;29210 -1;31779 -1;38294 -1;38402 -1;38917 -1;39043 -1;27313 -1;29160 -1;29234 -1;31794 -1;37234 -1;37343 -1;38922 -1;39061 -1;37281 -1;38988 -1;37552 -1;39831 -1;41239 -1;41330 -1;41390 -1;41447 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09656 B11712.83;18645 B11712.132;20177 B11712.86;20419 B11712.117;21140 B11712.87;28290 B11712.133;28603 B11712.90;31355 B11712.119;31482 B11712.91;28340 B11712.134;31657 B11712.94;29210 B11712.121;31779 B11712.95;38294 B11712.135;38402 B11712.98;38917 B11712.153;39043 B11712.99;27313 B11712.155;29160 B11712.102;29234 B11712.125;31794 B11712.103;37234 B11712.137;37343 B11712.106;38922 B11712.127;39061 B11712.107;37281 B11712.138;38988 B11712.110;37552 B11712.129;39831 B11712.111;41239 B11712.139;41330 B11712.114;41390 B11712.131;41447 B11712.115"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11776
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11792

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09652 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3113691) 67108864, degreeTerms% "09652 1;09655 -1;24216 -1;24992 -1;28285 -1;28596 -1;28290 -1;28603 -1;31355 -1;31482 -1;32602 -1;35057 -1;37229 -1;37326 -1;38294 -1;38402 -1;38917 -1;39043 -1;32595 -1;35068 -1;38301 -1;38408 -1;37234 -1;37343 -1;38922 -1;39061 -1;41130 -1;41172 -1;41234 -1;41325 -1;41239 -1;41330 -1;41390 -1;41447 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09655 B11712.83;24216 B11712.156;24992 B11712.88;28285 B11712.118;28596 B11712.89;28290 B11712.133;28603 B11712.90;31355 B11712.119;31482 B11712.91;32602 B11712.141;35057 B11712.96;37229 B11712.122;37326 B11712.97;38294 B11712.135;38402 B11712.98;38917 B11712.153;39043 B11712.99;32595 B11712.142;35068 B11712.104;38301 B11712.126;38408 B11712.105;37234 B11712.137;37343 B11712.106;38922 B11712.127;39061 B11712.107;41130 B11712.157;41172 B11712.112;41234 B11712.130;41325 B11712.113;41239 B11712.139;41330 B11712.114;41390 B11712.131;41447 B11712.115"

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
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09652 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1197857) 33554432, degreeTerms% "09652 1;09654 -1;25767 -1;27564 -1;27308 -1;29146 -1;28340 -1;31657 -1;29210 -1;31779 -1;32602 -1;35057 -1;37229 -1;37326 -1;38294 -1;38402 -1;38917 -1;39043 -1;37046 -1;38801 -1;37256 -1;38960 -1;37281 -1;38988 -1;37552 -1;39831 -1;41130 -1;41172 -1;41234 -1;41325 -1;41239 -1;41330 -1;41390 -1;41447 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09654 B11712.83;25767 B11712.144;27564 B11712.92;27308 B11712.120;29146 B11712.93;28340 B11712.134;31657 B11712.94;29210 B11712.121;31779 B11712.95;32602 B11712.141;35057 B11712.96;37229 B11712.122;37326 B11712.97;38294 B11712.135;38402 B11712.98;38917 B11712.153;39043 B11712.99;37046 B11712.145;38801 B11712.108;37256 B11712.128;38960 B11712.109;37281 B11712.138;38988 B11712.110;37552 B11712.129;39831 B11712.111;41130 B11712.157;41172 B11712.112;41234 B11712.130;41325 B11712.113;41239 B11712.139;41330 B11712.114;41390 B11712.131;41447 B11712.115"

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
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09652 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-3303283) 67108864, degreeTerms% "09652 1;09653 -1;25770 -1;27577 -1;28327 -1;31661 -1;27313 -1;29160 -1;29234 -1;31794 -1;32595 -1;35068 -1;38301 -1;38408 -1;37234 -1;37343 -1;38922 -1;39061 -1;37046 -1;38801 -1;37256 -1;38960 -1;37281 -1;38988 -1;37552 -1;39831 -1;41130 -1;41172 -1;41234 -1;41325 -1;41239 -1;41330 -1;41390 -1;41447 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09653 B11712.83;25770 B11712.146;27577 B11712.100;28327 B11712.124;31661 B11712.101;27313 B11712.155;29160 B11712.102;29234 B11712.125;31794 B11712.103;32595 B11712.142;35068 B11712.104;38301 B11712.126;38408 B11712.105;37234 B11712.137;37343 B11712.106;38922 B11712.127;39061 B11712.107;37046 B11712.145;38801 B11712.108;37256 B11712.128;38960 B11712.109;37281 B11712.138;38988 B11712.110;37552 B11712.129;39831 B11712.111;41130 B11712.157;41172 B11712.112;41234 B11712.130;41325 B11712.113;41239 B11712.139;41330 B11712.114;41390 B11712.131;41447 B11712.115"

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
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09659 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1189333) 67108864, degreeTerms% "09659 1;09665 -1;18260 -1;20173 -1;20178 -1;21141 -1;24995 -1;28597 -1;28605 -1;31483 -1;27562 -1;29145 -1;31656 -1;31778 -1;35058 -1;37327 -1;38403 -1;39044 -1;27578 -1;31668 -1;29168 -1;31803 -1;35073 -1;38409 -1;37344 -1;39062 -1;38800 -1;38959 -1;38979 -1;39830 -1;41173 -1;41326 -1;41331 -1;41448 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09665 B11712.83;18260 B11712.84;20173 B11712.85;20178 B11712.86;21141 B11712.87;24995 B11712.88;28597 B11712.89;28605 B11712.90;31483 B11712.91;27562 B11712.92;29145 B11712.93;31656 B11712.94;31778 B11712.95;35058 B11712.96;37327 B11712.97;38403 B11712.98;39044 B11712.99;27578 B11712.100;31668 B11712.101;29168 B11712.102;31803 B11712.103;35073 B11712.104;38409 B11712.105;37344 B11712.106;39062 B11712.107;38800 B11712.108;38959 B11712.109;38979 B11712.110;39830 B11712.111;41173 B11712.112;41326 B11712.113;41331 B11712.114;41448 B11712.115"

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
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09659 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3557453) 67108864, degreeTerms% "09659 1;09664 -1;18640 -1;20173 -1;20418 -1;21141 -1;28286 -1;28597 -1;31356 -1;31483 -1;27307 -1;29145 -1;29208 -1;31778 -1;37228 -1;37327 -1;38916 -1;39044 -1;28326 -1;31668 -1;29226 -1;31803 -1;38302 -1;38409 -1;38923 -1;39062 -1;37255 -1;38959 -1;37551 -1;39830 -1;41235 -1;41326 -1;41391 -1;41448 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09664 B11712.83;18640 B11712.116;20173 B11712.85;20418 B11712.117;21141 B11712.87;28286 B11712.118;28597 B11712.89;31356 B11712.119;31483 B11712.91;27307 B11712.120;29145 B11712.93;29208 B11712.121;31778 B11712.95;37228 B11712.152;37327 B11712.97;38916 B11712.153;39044 B11712.99;28326 B11712.124;31668 B11712.101;29226 B11712.125;31803 B11712.103;38302 B11712.126;38409 B11712.105;38923 B11712.127;39062 B11712.107;37255 B11712.128;38959 B11712.109;37551 B11712.129;39830 B11712.111;41235 B11712.130;41326 B11712.113;41391 B11712.131;41448 B11712.115"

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
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09659 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-584273) 16777216, degreeTerms% "09659 1;09663 -1;18652 -1;20178 -1;20418 -1;21141 -1;28292 -1;28605 -1;31356 -1;31483 -1;28316 -1;31656 -1;29208 -1;31778 -1;38295 -1;38403 -1;38916 -1;39044 -1;27319 -1;29168 -1;29226 -1;31803 -1;37235 -1;37344 -1;38923 -1;39062 -1;37273 -1;38979 -1;37551 -1;39830 -1;41240 -1;41331 -1;41391 -1;41448 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09663 B11712.83;18652 B11712.132;20178 B11712.86;20418 B11712.117;21141 B11712.87;28292 B11712.133;28605 B11712.90;31356 B11712.119;31483 B11712.91;28316 B11712.134;31656 B11712.94;29208 B11712.121;31778 B11712.95;38295 B11712.135;38403 B11712.98;38916 B11712.153;39044 B11712.99;27319 B11712.136;29168 B11712.102;29226 B11712.125;31803 B11712.103;37235 B11712.137;37344 B11712.106;38923 B11712.127;39062 B11712.107;37273 B11712.138;38979 B11712.110;37551 B11712.129;39830 B11712.111;41240 B11712.139;41331 B11712.114;41391 B11712.131;41448 B11712.115"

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
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09659 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-4222155) 67108864, degreeTerms% "09659 1;09662 -1;24230 -1;24995 -1;28286 -1;28597 -1;28292 -1;28605 -1;31356 -1;31483 -1;32623 -1;35058 -1;37228 -1;37327 -1;38295 -1;38403 -1;38916 -1;39044 -1;32640 -1;35073 -1;38302 -1;38409 -1;37235 -1;37344 -1;38923 -1;39062 -1;41140 -1;41173 -1;41235 -1;41326 -1;41240 -1;41331 -1;41391 -1;41448 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09662 B11712.83;24230 B11712.140;24995 B11712.88;28286 B11712.118;28597 B11712.89;28292 B11712.133;28605 B11712.90;31356 B11712.119;31483 B11712.91;32623 B11712.141;35058 B11712.96;37228 B11712.152;37327 B11712.97;38295 B11712.135;38403 B11712.98;38916 B11712.153;39044 B11712.99;32640 B11712.142;35073 B11712.104;38302 B11712.126;38409 B11712.105;37235 B11712.137;37344 B11712.106;38923 B11712.127;39062 B11712.107;41140 B11712.143;41173 B11712.112;41235 B11712.130;41326 B11712.113;41240 B11712.139;41331 B11712.114;41391 B11712.131;41448 B11712.115"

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
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09659 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1723549) 33554432, degreeTerms% "09659 1;09661 -1;25749 -1;27562 -1;27307 -1;29145 -1;28316 -1;31656 -1;29208 -1;31778 -1;32623 -1;35058 -1;37228 -1;37327 -1;38295 -1;38403 -1;38916 -1;39044 -1;37041 -1;38800 -1;37255 -1;38959 -1;37273 -1;38979 -1;37551 -1;39830 -1;41140 -1;41173 -1;41235 -1;41326 -1;41240 -1;41331 -1;41391 -1;41448 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09661 B11712.83;25749 B11712.144;27562 B11712.92;27307 B11712.120;29145 B11712.93;28316 B11712.134;31656 B11712.94;29208 B11712.121;31778 B11712.95;32623 B11712.141;35058 B11712.96;37228 B11712.152;37327 B11712.97;38295 B11712.135;38403 B11712.98;38916 B11712.153;39044 B11712.99;37041 B11712.158;38800 B11712.108;37255 B11712.128;38959 B11712.109;37273 B11712.138;38979 B11712.110;37551 B11712.129;39830 B11712.111;41140 B11712.143;41173 B11712.112;41235 B11712.130;41326 B11712.113;41240 B11712.139;41331 B11712.114;41391 B11712.131;41448 B11712.115"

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
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09659 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-503297) 16777216, degreeTerms% "09659 1;09660 -1;25774 -1;27578 -1;28326 -1;31668 -1;27319 -1;29168 -1;29226 -1;31803 -1;32640 -1;35073 -1;38302 -1;38409 -1;37235 -1;37344 -1;38923 -1;39062 -1;37041 -1;38800 -1;37255 -1;38959 -1;37273 -1;38979 -1;37551 -1;39830 -1;41140 -1;41173 -1;41235 -1;41326 -1;41240 -1;41331 -1;41391 -1;41448 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09660 B11712.83;25774 B11712.146;27578 B11712.100;28326 B11712.124;31668 B11712.101;27319 B11712.136;29168 B11712.102;29226 B11712.125;31803 B11712.103;32640 B11712.142;35073 B11712.104;38302 B11712.126;38409 B11712.105;37235 B11712.137;37344 B11712.106;38923 B11712.127;39062 B11712.107;37041 B11712.158;38800 B11712.108;37255 B11712.128;38959 B11712.109;37273 B11712.138;38979 B11712.110;37551 B11712.129;39830 B11712.111;41140 B11712.143;41173 B11712.112;41235 B11712.130;41326 B11712.113;41240 B11712.139;41331 B11712.114;41391 B11712.131;41448 B11712.115"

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
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09666 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (625293) 67108864, degreeTerms% "09666 1;09672 -1;18261 -1;20181 -1;20187 -1;21147 -1;24996 -1;28618 -1;28626 -1;31491 -1;27565 -1;29182 -1;31680 -1;31826 -1;35045 -1;37349 -1;38415 -1;39068 -1;27589 -1;31687 -1;29193 -1;31832 -1;35060 -1;38422 -1;37358 -1;39078 -1;38826 -1;39022 -1;39026 -1;39851 -1;41174 -1;41334 -1;41340 -1;41449 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09672 B11712.83;18261 B11712.84;20181 B11712.85;20187 B11712.86;21147 B11712.87;24996 B11712.88;28618 B11712.89;28626 B11712.90;31491 B11712.91;27565 B11712.92;29182 B11712.93;31680 B11712.94;31826 B11712.95;35045 B11712.96;37349 B11712.97;38415 B11712.98;39068 B11712.99;27589 B11712.100;31687 B11712.101;29193 B11712.102;31832 B11712.103;35060 B11712.104;38422 B11712.105;37358 B11712.106;39078 B11712.107;38826 B11712.108;39022 B11712.109;39026 B11712.110;39851 B11712.111;41174 B11712.112;41334 B11712.113;41340 B11712.114;41449 B11712.115"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09666 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1134699) 67108864, degreeTerms% "09666 1;09671 -1;18668 -1;20181 -1;20434 -1;21147 -1;28296 -1;28618 -1;31358 -1;31491 -1;27323 -1;29182 -1;29263 -1;31826 -1;37230 -1;37349 -1;38929 -1;39068 -1;28366 -1;31687 -1;29266 -1;31832 -1;38317 -1;38422 -1;38938 -1;39078 -1;37306 -1;39022 -1;37567 -1;39851 -1;41243 -1;41334 -1;41392 -1;41449 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09671 B11712.83;18668 B11712.116;20181 B11712.85;20434 B11712.117;21147 B11712.87;28296 B11712.118;28618 B11712.89;31358 B11712.119;31491 B11712.91;27323 B11712.149;29182 B11712.93;29263 B11712.121;31826 B11712.95;37230 B11712.122;37349 B11712.97;38929 B11712.123;39068 B11712.99;28366 B11712.124;31687 B11712.101;29266 B11712.125;31832 B11712.103;38317 B11712.126;38422 B11712.105;38938 B11712.127;39078 B11712.107;37306 B11712.128;39022 B11712.109;37567 B11712.129;39851 B11712.111;41243 B11712.130;41334 B11712.113;41392 B11712.131;41449 B11712.115"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09666 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-453705) 8388608, degreeTerms% "09666 1;09670 -1;18672 -1;20187 -1;20434 -1;21147 -1;28303 -1;28626 -1;31358 -1;31491 -1;28361 -1;31680 -1;29263 -1;31826 -1;38308 -1;38415 -1;38929 -1;39068 -1;27329 -1;29193 -1;29266 -1;31832 -1;37240 -1;37358 -1;38938 -1;39078 -1;37310 -1;39026 -1;37567 -1;39851 -1;41249 -1;41340 -1;41392 -1;41449 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09670 B11712.83;18672 B11712.132;20187 B11712.86;20434 B11712.117;21147 B11712.87;28303 B11712.133;28626 B11712.90;31358 B11712.119;31491 B11712.91;28361 B11712.134;31680 B11712.94;29263 B11712.121;31826 B11712.95;38308 B11712.135;38415 B11712.98;38929 B11712.123;39068 B11712.99;27329 B11712.136;29193 B11712.102;29266 B11712.125;31832 B11712.103;37240 B11712.150;37358 B11712.106;38938 B11712.127;39078 B11712.107;37310 B11712.138;39026 B11712.110;37567 B11712.129;39851 B11712.111;41249 B11712.139;41340 B11712.114;41392 B11712.131;41449 B11712.115"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09666 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (858885) 67108864, degreeTerms% "09666 1;09669 -1;24231 -1;24996 -1;28296 -1;28618 -1;28303 -1;28626 -1;31358 -1;31491 -1;32614 -1;35045 -1;37230 -1;37349 -1;38308 -1;38415 -1;38929 -1;39068 -1;32636 -1;35060 -1;38317 -1;38422 -1;37240 -1;37358 -1;38938 -1;39078 -1;41135 -1;41174 -1;41243 -1;41334 -1;41249 -1;41340 -1;41392 -1;41449 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09669 B11712.83;24231 B11712.140;24996 B11712.88;28296 B11712.118;28618 B11712.89;28303 B11712.133;28626 B11712.90;31358 B11712.119;31491 B11712.91;32614 B11712.141;35045 B11712.96;37230 B11712.122;37349 B11712.97;38308 B11712.135;38415 B11712.98;38929 B11712.123;39068 B11712.99;32636 B11712.142;35060 B11712.104;38317 B11712.126;38422 B11712.105;37240 B11712.150;37358 B11712.106;38938 B11712.127;39078 B11712.107;41135 B11712.154;41174 B11712.112;41243 B11712.130;41334 B11712.113;41249 B11712.139;41340 B11712.114;41392 B11712.131;41449 B11712.115"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09666 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (51683) 16777216, degreeTerms% "09666 1;09668 -1;25738 -1;27565 -1;27323 -1;29182 -1;28361 -1;31680 -1;29263 -1;31826 -1;32614 -1;35045 -1;37230 -1;37349 -1;38308 -1;38415 -1;38929 -1;39068 -1;37043 -1;38826 -1;37306 -1;39022 -1;37310 -1;39026 -1;37567 -1;39851 -1;41135 -1;41174 -1;41243 -1;41334 -1;41249 -1;41340 -1;41392 -1;41449 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09668 B11712.83;25738 B11712.144;27565 B11712.92;27323 B11712.149;29182 B11712.93;28361 B11712.134;31680 B11712.94;29263 B11712.121;31826 B11712.95;32614 B11712.141;35045 B11712.96;37230 B11712.122;37349 B11712.97;38308 B11712.135;38415 B11712.98;38929 B11712.123;39068 B11712.99;37043 B11712.159;38826 B11712.108;37306 B11712.128;39022 B11712.109;37310 B11712.138;39026 B11712.110;37567 B11712.129;39851 B11712.111;41135 B11712.154;41174 B11712.112;41243 B11712.130;41334 B11712.113;41249 B11712.139;41340 B11712.114;41392 B11712.131;41449 B11712.115"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09666 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-614469) 16777216, degreeTerms% "09666 1;09667 -1;25780 -1;27589 -1;28366 -1;31687 -1;27329 -1;29193 -1;29266 -1;31832 -1;32636 -1;35060 -1;38317 -1;38422 -1;37240 -1;37358 -1;38938 -1;39078 -1;37043 -1;38826 -1;37306 -1;39022 -1;37310 -1;39026 -1;37567 -1;39851 -1;41135 -1;41174 -1;41243 -1;41334 -1;41249 -1;41340 -1;41392 -1;41449 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09667 B11712.83;25780 B11712.146;27589 B11712.100;28366 B11712.124;31687 B11712.101;27329 B11712.136;29193 B11712.102;29266 B11712.125;31832 B11712.103;32636 B11712.142;35060 B11712.104;38317 B11712.126;38422 B11712.105;37240 B11712.150;37358 B11712.106;38938 B11712.127;39078 B11712.107;37043 B11712.159;38826 B11712.108;37306 B11712.128;39022 B11712.109;37310 B11712.138;39026 B11712.110;37567 B11712.129;39851 B11712.111;41135 B11712.154;41174 B11712.112;41243 B11712.130;41334 B11712.113;41249 B11712.139;41340 B11712.114;41392 B11712.131;41449 B11712.115"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09673 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-823161) 33554432, degreeTerms% "09673 1;09677 -1;18262 -1;20182 -2;21148 -1;24997 -1;28619 -2;31492 -1;27568 -2;29184 -2;31682 -2;31827 -2;35047 -2;37350 -2;38416 -2;39069 -2;38827 -1;39023 -2;39852 -1;41175 -1;41335 -2;41450 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09677 B11712.147;18262 B11712.84;20182 B11712.85;20182 B11712.86;21148 B11712.87;24997 B11712.88;28619 B11712.89;28619 B11712.90;31492 B11712.91;27568 B11712.92;29184 B11712.93;31682 B11712.94;31827 B11712.95;35047 B11712.96;37350 B11712.97;38416 B11712.98;39069 B11712.99;27568 B11712.100;31682 B11712.101;29184 B11712.102;31827 B11712.103;35047 B11712.104;38416 B11712.105;37350 B11712.106;39069 B11712.107;38827 B11712.108;39023 B11712.109;39023 B11712.110;39852 B11712.111;41175 B11712.112;41335 B11712.113;41335 B11712.114;41450 B11712.115"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11792
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11808

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09673 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (209079) 67108864, degreeTerms% "09673 1;09676 -1;18669 -1;20182 -1;20435 -1;21148 -1;28297 -1;28619 -1;31359 -1;31492 -1;27325 -1;29184 -1;29264 -2;31827 -2;37232 -1;37350 -1;38930 -2;39069 -2;28363 -1;31682 -1;38309 -1;38416 -1;37307 -1;39023 -1;37568 -1;39852 -1;41244 -1;41335 -1;41393 -1;41450 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09676 B11712.147;18669 B11712.116;20182 B11712.85;20435 B11712.117;21148 B11712.87;28297 B11712.118;28619 B11712.89;31359 B11712.119;31492 B11712.91;27325 B11712.149;29184 B11712.93;29264 B11712.121;31827 B11712.95;37232 B11712.122;37350 B11712.97;38930 B11712.123;39069 B11712.99;28363 B11712.124;31682 B11712.101;29264 B11712.125;31827 B11712.103;38309 B11712.126;38416 B11712.105;38930 B11712.127;39069 B11712.107;37307 B11712.128;39023 B11712.109;37568 B11712.129;39852 B11712.111;41244 B11712.130;41335 B11712.113;41393 B11712.131;41450 B11712.115"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09673 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (209079) 67108864, degreeTerms% "09673 1;09676 -1;18669 -1;20182 -1;20435 -1;21148 -1;28297 -1;28619 -1;31359 -1;31492 -1;28363 -1;31682 -1;29264 -2;31827 -2;38309 -1;38416 -1;38930 -2;39069 -2;27325 -1;29184 -1;37232 -1;37350 -1;37307 -1;39023 -1;37568 -1;39852 -1;41244 -1;41335 -1;41393 -1;41450 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09676 B11712.147;18669 B11712.116;20182 B11712.85;20435 B11712.117;21148 B11712.87;28297 B11712.118;28619 B11712.89;31359 B11712.119;31492 B11712.91;27325 B11712.149;29184 B11712.93;29264 B11712.121;31827 B11712.95;37232 B11712.122;37350 B11712.97;38930 B11712.123;39069 B11712.99;28363 B11712.124;31682 B11712.101;29264 B11712.125;31827 B11712.103;38309 B11712.126;38416 B11712.105;38930 B11712.127;39069 B11712.107;37307 B11712.128;39023 B11712.109;37568 B11712.129;39852 B11712.111;41244 B11712.130;41335 B11712.113;41393 B11712.131;41450 B11712.115"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09673 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-3048789) 33554432, degreeTerms% "09673 1;09675 -1;24232 -1;24997 -1;28297 -2;28619 -2;31359 -1;31492 -1;32618 -2;35047 -2;37232 -2;37350 -2;38309 -2;38416 -2;38930 -2;39069 -2;41136 -1;41175 -1;41244 -2;41335 -2;41393 -1;41450 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09675 B11712.147;24232 B11712.140;24997 B11712.88;28297 B11712.118;28619 B11712.89;28297 B11712.133;28619 B11712.90;31359 B11712.119;31492 B11712.91;32618 B11712.141;35047 B11712.96;37232 B11712.122;37350 B11712.97;38309 B11712.135;38416 B11712.98;38930 B11712.123;39069 B11712.99;32618 B11712.142;35047 B11712.104;38309 B11712.126;38416 B11712.105;37232 B11712.150;37350 B11712.106;38930 B11712.127;39069 B11712.107;41136 B11712.154;41175 B11712.112;41244 B11712.130;41335 B11712.113;41244 B11712.139;41335 B11712.114;41393 B11712.131;41450 B11712.115"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09673 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (52197) 8388608, degreeTerms% "09673 1;09674 -1;25745 -1;27568 -1;27325 -1;29184 -1;28363 -1;31682 -1;29264 -1;31827 -1;32618 -1;35047 -1;37232 -1;37350 -1;38309 -1;38416 -1;38930 -1;39069 -1;37045 -1;38827 -1;37307 -2;39023 -2;37568 -1;39852 -1;41136 -1;41175 -1;41244 -2;41335 -2;41393 -1;41450 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09674 B11712.147;25745 B11712.144;27568 B11712.92;27325 B11712.149;29184 B11712.93;28363 B11712.134;31682 B11712.94;29264 B11712.121;31827 B11712.95;32618 B11712.141;35047 B11712.96;37232 B11712.122;37350 B11712.97;38309 B11712.135;38416 B11712.98;38930 B11712.123;39069 B11712.99;37045 B11712.159;38827 B11712.108;37307 B11712.128;39023 B11712.109;37307 B11712.138;39023 B11712.110;37568 B11712.129;39852 B11712.111;41136 B11712.154;41175 B11712.112;41244 B11712.130;41335 B11712.113;41244 B11712.139;41335 B11712.114;41393 B11712.131;41450 B11712.115"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09673 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (52197) 8388608, degreeTerms% "09673 1;09674 -1;25745 -1;27568 -1;28363 -1;31682 -1;27325 -1;29184 -1;29264 -1;31827 -1;32618 -1;35047 -1;38309 -1;38416 -1;37232 -1;37350 -1;38930 -1;39069 -1;37045 -1;38827 -1;37307 -2;39023 -2;37568 -1;39852 -1;41136 -1;41175 -1;41244 -2;41335 -2;41393 -1;41450 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09674 B11712.147;25745 B11712.144;27568 B11712.92;27325 B11712.149;29184 B11712.93;28363 B11712.134;31682 B11712.94;29264 B11712.121;31827 B11712.95;32618 B11712.141;35047 B11712.96;37232 B11712.122;37350 B11712.97;38309 B11712.135;38416 B11712.98;38930 B11712.123;39069 B11712.99;37045 B11712.159;38827 B11712.108;37307 B11712.128;39023 B11712.109;37307 B11712.138;39023 B11712.110;37568 B11712.129;39852 B11712.111;41136 B11712.154;41175 B11712.112;41244 B11712.130;41335 B11712.113;41244 B11712.139;41335 B11712.114;41393 B11712.131;41450 B11712.115"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09678 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (922957) 67108864, degreeTerms% "09678 1;09684 -1;18264 -1;20183 -1;20192 -1;21150 -1;24999 -1;28620 -1;28630 -1;31494 -1;27569 -1;29161 -1;31662 -1;31796 -1;35049 -1;37352 -1;38417 -1;39071 -1;27594 -1;31689 -1;29195 -1;31835 -1;35063 -1;38426 -1;37364 -1;39085 -1;38819 -1;38992 -1;39014 -1;39847 -1;41176 -1;41336 -1;41343 -1;41451 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09684 B11712.83;18264 B11712.84;20183 B11712.85;20192 B11712.86;21150 B11712.87;24999 B11712.88;28620 B11712.89;28630 B11712.90;31494 B11712.91;27569 B11712.92;29161 B11712.93;31662 B11712.94;31796 B11712.95;35049 B11712.96;37352 B11712.97;38417 B11712.98;39071 B11712.99;27594 B11712.100;31689 B11712.101;29195 B11712.102;31835 B11712.103;35063 B11712.104;38426 B11712.105;37364 B11712.106;39085 B11712.107;38819 B11712.108;38992 B11712.109;39014 B11712.110;39847 B11712.111;41176 B11712.112;41336 B11712.113;41343 B11712.114;41451 B11712.115"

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
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09678 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-716487) 16777216, degreeTerms% "09678 1;09683 -1;18646 -1;20183 -1;20432 -1;21150 -1;28291 -1;28620 -1;31360 -1;31494 -1;27312 -1;29161 -1;29238 -1;31796 -1;37233 -1;37352 -1;38931 -1;39071 -1;28345 -1;31689 -1;29261 -1;31835 -1;38321 -1;38426 -1;38943 -1;39085 -1;37284 -1;38992 -1;37565 -1;39847 -1;41245 -1;41336 -1;41394 -1;41451 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09683 B11712.83;18646 B11712.116;20183 B11712.85;20432 B11712.117;21150 B11712.87;28291 B11712.151;28620 B11712.89;31360 B11712.119;31494 B11712.91;27312 B11712.149;29161 B11712.93;29238 B11712.121;31796 B11712.95;37233 B11712.122;37352 B11712.97;38931 B11712.123;39071 B11712.99;28345 B11712.124;31689 B11712.101;29261 B11712.125;31835 B11712.103;38321 B11712.126;38426 B11712.105;38943 B11712.127;39085 B11712.107;37284 B11712.128;38992 B11712.109;37565 B11712.129;39847 B11712.111;41245 B11712.130;41336 B11712.113;41394 B11712.131;41451 B11712.115"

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
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09678 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-180757) 67108864, degreeTerms% "09678 1;09682 -1;18674 -1;20192 -1;20432 -1;21150 -1;28305 -1;28630 -1;31360 -1;31494 -1;28358 -1;31662 -1;29238 -1;31796 -1;38310 -1;38417 -1;38931 -1;39071 -1;27331 -1;29195 -1;29261 -1;31835 -1;37243 -1;37364 -1;38943 -1;39085 -1;37303 -1;39014 -1;37565 -1;39847 -1;41252 -1;41343 -1;41394 -1;41451 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09682 B11712.83;18674 B11712.132;20192 B11712.86;20432 B11712.117;21150 B11712.87;28305 B11712.133;28630 B11712.90;31360 B11712.119;31494 B11712.91;28358 B11712.134;31662 B11712.94;29238 B11712.121;31796 B11712.95;38310 B11712.135;38417 B11712.98;38931 B11712.123;39071 B11712.99;27331 B11712.136;29195 B11712.102;29261 B11712.125;31835 B11712.103;37243 B11712.150;37364 B11712.106;38943 B11712.127;39085 B11712.107;37303 B11712.138;39014 B11712.110;37565 B11712.129;39847 B11712.111;41252 B11712.139;41343 B11712.114;41394 B11712.131;41451 B11712.115"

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
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09678 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-327931) 16777216, degreeTerms% "09678 1;09681 -1;24217 -1;24999 -1;28291 -1;28620 -1;28305 -1;28630 -1;31360 -1;31494 -1;32590 -1;35049 -1;37233 -1;37352 -1;38310 -1;38417 -1;38931 -1;39071 -1;32603 -1;35063 -1;38321 -1;38426 -1;37243 -1;37364 -1;38943 -1;39085 -1;41127 -1;41176 -1;41245 -1;41336 -1;41252 -1;41343 -1;41394 -1;41451 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09681 B11712.83;24217 B11712.140;24999 B11712.88;28291 B11712.151;28620 B11712.89;28305 B11712.133;28630 B11712.90;31360 B11712.119;31494 B11712.91;32590 B11712.141;35049 B11712.96;37233 B11712.122;37352 B11712.97;38310 B11712.135;38417 B11712.98;38931 B11712.123;39071 B11712.99;32603 B11712.142;35063 B11712.104;38321 B11712.126;38426 B11712.105;37243 B11712.150;37364 B11712.106;38943 B11712.127;39085 B11712.107;41127 B11712.154;41176 B11712.112;41245 B11712.130;41336 B11712.113;41252 B11712.139;41343 B11712.114;41394 B11712.131;41451 B11712.115"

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
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09678 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1574053) 67108864, degreeTerms% "09678 1;09680 -1;25742 -1;27569 -1;27312 -1;29161 -1;28358 -1;31662 -1;29238 -1;31796 -1;32590 -1;35049 -1;37233 -1;37352 -1;38310 -1;38417 -1;38931 -1;39071 -1;37048 -1;38819 -1;37284 -1;38992 -1;37303 -1;39014 -1;37565 -1;39847 -1;41127 -1;41176 -1;41245 -1;41336 -1;41252 -1;41343 -1;41394 -1;41451 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09680 B11712.83;25742 B11712.144;27569 B11712.92;27312 B11712.149;29161 B11712.93;28358 B11712.134;31662 B11712.94;29238 B11712.121;31796 B11712.95;32590 B11712.141;35049 B11712.96;37233 B11712.122;37352 B11712.97;38310 B11712.135;38417 B11712.98;38931 B11712.123;39071 B11712.99;37048 B11712.159;38819 B11712.108;37284 B11712.128;38992 B11712.109;37303 B11712.138;39014 B11712.110;37565 B11712.129;39847 B11712.111;41127 B11712.154;41176 B11712.112;41245 B11712.130;41336 B11712.113;41252 B11712.139;41343 B11712.114;41394 B11712.131;41451 B11712.115"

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
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09678 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-65859) 2097152, degreeTerms% "09678 1;09679 -1;25781 -1;27594 -1;28345 -1;31689 -1;27331 -1;29195 -1;29261 -1;31835 -1;32603 -1;35063 -1;38321 -1;38426 -1;37243 -1;37364 -1;38943 -1;39085 -1;37048 -1;38819 -1;37284 -1;38992 -1;37303 -1;39014 -1;37565 -1;39847 -1;41127 -1;41176 -1;41245 -1;41336 -1;41252 -1;41343 -1;41394 -1;41451 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09679 B11712.83;25781 B11712.146;27594 B11712.100;28345 B11712.124;31689 B11712.101;27331 B11712.136;29195 B11712.102;29261 B11712.125;31835 B11712.103;32603 B11712.142;35063 B11712.104;38321 B11712.126;38426 B11712.105;37243 B11712.150;37364 B11712.106;38943 B11712.127;39085 B11712.107;37048 B11712.159;38819 B11712.108;37284 B11712.128;38992 B11712.109;37303 B11712.138;39014 B11712.110;37565 B11712.129;39847 B11712.111;41127 B11712.154;41176 B11712.112;41245 B11712.130;41336 B11712.113;41252 B11712.139;41343 B11712.114;41394 B11712.131;41451 B11712.115"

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
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09685 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1036359) 67108864, degreeTerms% "09685 1;09691 -1;18265 -1;20184 -1;20193 -1;21151 -1;25002 -1;28622 -1;28631 -1;31495 -1;27570 -1;29169 -1;31669 -1;31805 -1;35052 -1;37353 -1;38418 -1;39072 -1;27592 -1;31688 -1;29194 -1;31834 -1;35064 -1;38427 -1;37365 -1;39086 -1;38812 -1;38983 -1;39008 -1;39842 -1;41177 -1;41337 -1;41344 -1;41452 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09691 B11712.83;18265 B11712.84;20184 B11712.85;20193 B11712.86;21151 B11712.87;25002 B11712.88;28622 B11712.89;28631 B11712.90;31495 B11712.91;27570 B11712.92;29169 B11712.93;31669 B11712.94;31805 B11712.95;35052 B11712.96;37353 B11712.97;38418 B11712.98;39072 B11712.99;27592 B11712.100;31688 B11712.101;29194 B11712.102;31834 B11712.103;35064 B11712.104;38427 B11712.105;37365 B11712.106;39086 B11712.107;38812 B11712.108;38983 B11712.109;39008 B11712.110;39842 B11712.111;41177 B11712.112;41337 B11712.113;41344 B11712.114;41452 B11712.115"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09685 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2304545) 67108864, degreeTerms% "09685 1;09690 -1;18653 -1;20184 -1;20426 -1;21151 -1;28299 -1;28622 -1;31361 -1;31495 -1;27319 -1;29169 -1;29230 -1;31805 -1;37235 -1;37353 -1;38932 -1;39072 -1;28321 -1;31688 -1;29252 -1;31834 -1;38322 -1;38427 -1;38944 -1;39086 -1;37276 -1;38983 -1;37561 -1;39842 -1;41246 -1;41337 -1;41395 -1;41452 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09690 B11712.83;18653 B11712.116;20184 B11712.85;20426 B11712.117;21151 B11712.87;28299 B11712.118;28622 B11712.89;31361 B11712.119;31495 B11712.91;27319 B11712.149;29169 B11712.93;29230 B11712.121;31805 B11712.95;37235 B11712.122;37353 B11712.97;38932 B11712.123;39072 B11712.99;28321 B11712.124;31688 B11712.101;29252 B11712.125;31834 B11712.103;38322 B11712.126;38427 B11712.105;38944 B11712.127;39086 B11712.107;37276 B11712.128;38983 B11712.109;37561 B11712.129;39842 B11712.111;41246 B11712.130;41337 B11712.113;41395 B11712.131;41452 B11712.115"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09685 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1542373) 67108864, degreeTerms% "09685 1;09689 -1;18673 -1;20193 -1;20426 -1;21151 -1;28306 -1;28631 -1;31361 -1;31495 -1;28354 -1;31669 -1;29230 -1;31805 -1;38311 -1;38418 -1;38932 -1;39072 -1;27330 -1;29194 -1;29252 -1;31834 -1;37244 -1;37365 -1;38944 -1;39086 -1;37298 -1;39008 -1;37561 -1;39842 -1;41253 -1;41344 -1;41395 -1;41452 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09689 B11712.83;18673 B11712.132;20193 B11712.86;20426 B11712.117;21151 B11712.87;28306 B11712.133;28631 B11712.90;31361 B11712.119;31495 B11712.91;28354 B11712.134;31669 B11712.94;29230 B11712.121;31805 B11712.95;38311 B11712.135;38418 B11712.98;38932 B11712.123;39072 B11712.99;27330 B11712.136;29194 B11712.102;29252 B11712.125;31834 B11712.103;37244 B11712.150;37365 B11712.106;38944 B11712.127;39086 B11712.107;37298 B11712.138;39008 B11712.110;37561 B11712.129;39842 B11712.111;41253 B11712.139;41344 B11712.114;41395 B11712.131;41452 B11712.115"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09685 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2278073) 67108864, degreeTerms% "09685 1;09688 -1;24233 -1;25002 -1;28299 -1;28622 -1;28306 -1;28631 -1;31361 -1;31495 -1;32620 -1;35052 -1;37235 -1;37353 -1;38311 -1;38418 -1;38932 -1;39072 -1;32624 -1;35064 -1;38322 -1;38427 -1;37244 -1;37365 -1;38944 -1;39086 -1;41140 -1;41177 -1;41246 -1;41337 -1;41253 -1;41344 -1;41395 -1;41452 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09688 B11712.83;24233 B11712.140;25002 B11712.88;28299 B11712.118;28622 B11712.89;28306 B11712.133;28631 B11712.90;31361 B11712.119;31495 B11712.91;32620 B11712.141;35052 B11712.96;37235 B11712.122;37353 B11712.97;38311 B11712.135;38418 B11712.98;38932 B11712.123;39072 B11712.99;32624 B11712.142;35064 B11712.104;38322 B11712.126;38427 B11712.105;37244 B11712.150;37365 B11712.106;38944 B11712.127;39086 B11712.107;41140 B11712.154;41177 B11712.112;41246 B11712.130;41337 B11712.113;41253 B11712.139;41344 B11712.114;41395 B11712.131;41452 B11712.115"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09685 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-10413) 1048576, degreeTerms% "09685 1;09687 -1;25743 -1;27570 -1;27319 -1;29169 -1;28354 -1;31669 -1;29230 -1;31805 -1;32620 -1;35052 -1;37235 -1;37353 -1;38311 -1;38418 -1;38932 -1;39072 -1;37041 -1;38812 -1;37276 -1;38983 -1;37298 -1;39008 -1;37561 -1;39842 -1;41140 -1;41177 -1;41246 -1;41337 -1;41253 -1;41344 -1;41395 -1;41452 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09687 B11712.83;25743 B11712.144;27570 B11712.92;27319 B11712.149;29169 B11712.93;28354 B11712.134;31669 B11712.94;29230 B11712.121;31805 B11712.95;32620 B11712.141;35052 B11712.96;37235 B11712.122;37353 B11712.97;38311 B11712.135;38418 B11712.98;38932 B11712.123;39072 B11712.99;37041 B11712.160;38812 B11712.108;37276 B11712.128;38983 B11712.109;37298 B11712.138;39008 B11712.110;37561 B11712.129;39842 B11712.111;41140 B11712.154;41177 B11712.112;41246 B11712.130;41337 B11712.113;41253 B11712.139;41344 B11712.114;41395 B11712.131;41452 B11712.115"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11808
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11824

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09685 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1020561) 67108864, degreeTerms% "09685 1;09686 -1;25753 -1;27592 -1;28321 -1;31688 -1;27330 -1;29194 -1;29252 -1;31834 -1;32624 -1;35064 -1;38322 -1;38427 -1;37244 -1;37365 -1;38944 -1;39086 -1;37041 -1;38812 -1;37276 -1;38983 -1;37298 -1;39008 -1;37561 -1;39842 -1;41140 -1;41177 -1;41246 -1;41337 -1;41253 -1;41344 -1;41395 -1;41452 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09686 B11712.83;25753 B11712.146;27592 B11712.100;28321 B11712.124;31688 B11712.101;27330 B11712.136;29194 B11712.102;29252 B11712.125;31834 B11712.103;32624 B11712.142;35064 B11712.104;38322 B11712.126;38427 B11712.105;37244 B11712.150;37365 B11712.106;38944 B11712.127;39086 B11712.107;37041 B11712.160;38812 B11712.108;37276 B11712.128;38983 B11712.109;37298 B11712.138;39008 B11712.110;37561 B11712.129;39842 B11712.111;41140 B11712.154;41177 B11712.112;41246 B11712.130;41337 B11712.113;41253 B11712.139;41344 B11712.114;41395 B11712.131;41452 B11712.115"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09692 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-23735) 16777216, degreeTerms% "09692 1;09698 -1;18266 -1;20185 -1;20189 -1;21153 -1;25000 -1;28623 -1;28627 -1;31497 -1;27573 -1;29186 -1;31685 -1;31830 -1;35050 -1;37356 -1;38420 -1;39076 -1;27590 -1;31663 -1;29163 -1;31797 -1;35062 -1;38423 -1;37360 -1;39080 -1;38820 -1;39013 -1;38993 -1;39848 -1;41178 -1;41338 -1;41341 -1;41453 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09698 B11712.83;18266 B11712.84;20185 B11712.85;20189 B11712.86;21153 B11712.87;25000 B11712.88;28623 B11712.89;28627 B11712.90;31497 B11712.91;27573 B11712.92;29186 B11712.93;31685 B11712.94;31830 B11712.95;35050 B11712.96;37356 B11712.97;38420 B11712.98;39076 B11712.99;27590 B11712.100;31663 B11712.101;29163 B11712.102;31797 B11712.103;35062 B11712.104;38423 B11712.105;37360 B11712.106;39080 B11712.107;38820 B11712.161;39013 B11712.109;38993 B11712.110;39848 B11712.162;41178 B11712.112;41338 B11712.113;41341 B11712.114;41453 B11712.115"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09692 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2812383) 67108864, degreeTerms% "09692 1;09697 -1;18671 -1;20185 -1;20433 -1;21153 -1;28300 -1;28623 -1;31362 -1;31497 -1;27328 -1;29186 -1;29260 -1;31830 -1;37237 -1;37356 -1;38936 -1;39076 -1;28360 -1;31663 -1;29239 -1;31797 -1;38318 -1;38423 -1;38932 -1;39080 -1;37302 -1;39013 -1;37566 -1;39848 -1;41247 -1;41338 -1;41396 -1;41453 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09697 B11712.83;18671 B11712.116;20185 B11712.85;20433 B11712.163;21153 B11712.87;28300 B11712.118;28623 B11712.89;31362 B11712.119;31497 B11712.91;27328 B11712.149;29186 B11712.93;29260 B11712.121;31830 B11712.95;37237 B11712.122;37356 B11712.97;38936 B11712.123;39076 B11712.99;28360 B11712.124;31663 B11712.101;29239 B11712.125;31797 B11712.103;38318 B11712.126;38423 B11712.105;38932 B11712.164;39080 B11712.107;37302 B11712.128;39013 B11712.109;37566 B11712.165;39848 B11712.162;41247 B11712.130;41338 B11712.113;41396 B11712.131;41453 B11712.115"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09692 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2782963) 67108864, degreeTerms% "09692 1;09696 -1;18647 -1;20189 -1;20433 -1;21153 -1;28292 -1;28627 -1;31362 -1;31497 -1;28343 -1;31685 -1;29260 -1;31830 -1;38313 -1;38420 -1;38936 -1;39076 -1;27314 -1;29163 -1;29239 -1;31797 -1;37235 -1;37360 -1;38932 -1;39080 -1;37285 -1;38993 -1;37566 -1;39848 -1;41250 -1;41341 -1;41396 -1;41453 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09696 B11712.83;18647 B11712.132;20189 B11712.86;20433 B11712.163;21153 B11712.87;28292 B11712.166;28627 B11712.90;31362 B11712.119;31497 B11712.91;28343 B11712.134;31685 B11712.94;29260 B11712.121;31830 B11712.95;38313 B11712.135;38420 B11712.98;38936 B11712.123;39076 B11712.99;27314 B11712.155;29163 B11712.102;29239 B11712.125;31797 B11712.103;37235 B11712.167;37360 B11712.106;38932 B11712.164;39080 B11712.107;37285 B11712.138;38993 B11712.110;37566 B11712.165;39848 B11712.162;41250 B11712.139;41341 B11712.114;41396 B11712.131;41453 B11712.115"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09692 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2197695) 33554432, degreeTerms% "09692 1;09695 -1;24218 -1;25000 -1;28300 -1;28623 -1;28292 -1;28627 -1;31362 -1;31497 -1;32599 -1;35050 -1;37237 -1;37356 -1;38313 -1;38420 -1;38936 -1;39076 -1;32594 -1;35062 -1;38318 -1;38423 -1;37235 -1;37360 -1;38932 -1;39080 -1;41128 -1;41178 -1;41247 -1;41338 -1;41250 -1;41341 -1;41396 -1;41453 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09695 B11712.83;24218 B11712.156;25000 B11712.88;28300 B11712.118;28623 B11712.89;28292 B11712.166;28627 B11712.90;31362 B11712.119;31497 B11712.91;32599 B11712.141;35050 B11712.96;37237 B11712.122;37356 B11712.97;38313 B11712.135;38420 B11712.98;38936 B11712.123;39076 B11712.99;32594 B11712.142;35062 B11712.104;38318 B11712.126;38423 B11712.105;37235 B11712.167;37360 B11712.106;38932 B11712.164;39080 B11712.107;41128 B11712.157;41178 B11712.112;41247 B11712.130;41338 B11712.113;41250 B11712.139;41341 B11712.114;41396 B11712.131;41453 B11712.115"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09692 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-435161) 8388608, degreeTerms% "09692 1;09694 -1;25746 -1;27573 -1;27328 -1;29186 -1;28343 -1;31685 -1;29260 -1;31830 -1;32599 -1;35050 -1;37237 -1;37356 -1;38313 -1;38420 -1;38936 -1;39076 -1;37050 -1;38820 -1;37302 -1;39013 -1;37285 -1;38993 -1;37566 -1;39848 -1;41128 -1;41178 -1;41247 -1;41338 -1;41250 -1;41341 -1;41396 -1;41453 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09694 B11712.83;25746 B11712.144;27573 B11712.92;27328 B11712.149;29186 B11712.93;28343 B11712.134;31685 B11712.94;29260 B11712.121;31830 B11712.95;32599 B11712.141;35050 B11712.96;37237 B11712.122;37356 B11712.97;38313 B11712.135;38420 B11712.98;38936 B11712.123;39076 B11712.99;37050 B11712.159;38820 B11712.161;37302 B11712.128;39013 B11712.109;37285 B11712.138;38993 B11712.110;37566 B11712.165;39848 B11712.162;41128 B11712.157;41178 B11712.112;41247 B11712.130;41338 B11712.113;41250 B11712.139;41341 B11712.114;41396 B11712.131;41453 B11712.115"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09692 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-6183451) 67108864, degreeTerms% "09692 1;09693 -1;25771 -1;27590 -1;28360 -1;31663 -1;27314 -1;29163 -1;29239 -1;31797 -1;32594 -1;35062 -1;38318 -1;38423 -1;37235 -1;37360 -1;38932 -1;39080 -1;37050 -1;38820 -1;37302 -1;39013 -1;37285 -1;38993 -1;37566 -1;39848 -1;41128 -1;41178 -1;41247 -1;41338 -1;41250 -1;41341 -1;41396 -1;41453 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09693 B11712.83;25771 B11712.146;27590 B11712.100;28360 B11712.124;31663 B11712.101;27314 B11712.155;29163 B11712.102;29239 B11712.125;31797 B11712.103;32594 B11712.142;35062 B11712.104;38318 B11712.126;38423 B11712.105;37235 B11712.167;37360 B11712.106;38932 B11712.164;39080 B11712.107;37050 B11712.159;38820 B11712.161;37302 B11712.128;39013 B11712.109;37285 B11712.138;38993 B11712.110;37566 B11712.165;39848 B11712.162;41128 B11712.157;41178 B11712.112;41247 B11712.130;41338 B11712.113;41250 B11712.139;41341 B11712.114;41396 B11712.131;41453 B11712.115"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09699 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-92861) 33554432, degreeTerms% "09699 1;09705 -1;18267 -1;20186 -1;20190 -1;21154 -1;25003 -1;28624 -1;28629 -1;31498 -1;27571 -1;29185 -1;31683 -1;31829 -1;35051 -1;37357 -1;38421 -1;39077 -1;27591 -1;31670 -1;29171 -1;31806 -1;35065 -1;38424 -1;37361 -1;39081 -1;38813 -1;39007 -1;38984 -1;39843 -1;41179 -1;41339 -1;41342 -1;41454 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09705 B11712.83;18267 B11712.84;20186 B11712.85;20190 B11712.86;21154 B11712.87;25003 B11712.88;28624 B11712.89;28629 B11712.90;31498 B11712.91;27571 B11712.92;29185 B11712.93;31683 B11712.94;31829 B11712.95;35051 B11712.96;37357 B11712.97;38421 B11712.98;39077 B11712.99;27591 B11712.100;31670 B11712.101;29171 B11712.102;31806 B11712.103;35065 B11712.104;38424 B11712.105;37361 B11712.106;39081 B11712.107;38813 B11712.161;39007 B11712.109;38984 B11712.110;39843 B11712.162;41179 B11712.112;41339 B11712.113;41342 B11712.114;41454 B11712.115"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09699 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-309287) 33554432, degreeTerms% "09699 1;09704 -1;18670 -1;20186 -1;20427 -1;21154 -1;28301 -1;28624 -1;31363 -1;31498 -1;27326 -1;29185 -1;29251 -1;31829 -1;37239 -1;37357 -1;38937 -1;39077 -1;28356 -1;31670 -1;29231 -1;31806 -1;38319 -1;38424 -1;38939 -1;39081 -1;37297 -1;39007 -1;37562 -1;39843 -1;41248 -1;41339 -1;41397 -1;41454 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09704 B11712.83;18670 B11712.116;20186 B11712.85;20427 B11712.163;21154 B11712.87;28301 B11712.118;28624 B11712.89;31363 B11712.119;31498 B11712.91;27326 B11712.149;29185 B11712.93;29251 B11712.121;31829 B11712.95;37239 B11712.122;37357 B11712.97;38937 B11712.123;39077 B11712.99;28356 B11712.124;31670 B11712.101;29231 B11712.125;31806 B11712.103;38319 B11712.126;38424 B11712.105;38939 B11712.127;39081 B11712.107;37297 B11712.128;39007 B11712.109;37562 B11712.165;39843 B11712.162;41248 B11712.130;41339 B11712.113;41397 B11712.131;41454 B11712.115"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09699 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-668987) 67108864, degreeTerms% "09699 1;09703 -1;18654 -1;20190 -1;20427 -1;21154 -1;28304 -1;28629 -1;31363 -1;31498 -1;28319 -1;31683 -1;29251 -1;31829 -1;38314 -1;38421 -1;38937 -1;39077 -1;27320 -1;29171 -1;29231 -1;31806 -1;37241 -1;37361 -1;38939 -1;39081 -1;37277 -1;38984 -1;37562 -1;39843 -1;41251 -1;41342 -1;41397 -1;41454 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09703 B11712.83;18654 B11712.132;20190 B11712.86;20427 B11712.163;21154 B11712.87;28304 B11712.133;28629 B11712.90;31363 B11712.119;31498 B11712.91;28319 B11712.134;31683 B11712.94;29251 B11712.121;31829 B11712.95;38314 B11712.135;38421 B11712.98;38937 B11712.123;39077 B11712.99;27320 B11712.136;29171 B11712.102;29231 B11712.125;31806 B11712.103;37241 B11712.150;37361 B11712.106;38939 B11712.127;39081 B11712.107;37277 B11712.138;38984 B11712.110;37562 B11712.165;39843 B11712.162;41251 B11712.139;41342 B11712.114;41397 B11712.131;41454 B11712.115"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09699 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2163121) 67108864, degreeTerms% "09699 1;09702 -1;24234 -1;25003 -1;28301 -1;28624 -1;28304 -1;28629 -1;31363 -1;31498 -1;32615 -1;35051 -1;37239 -1;37357 -1;38314 -1;38421 -1;38937 -1;39077 -1;32638 -1;35065 -1;38319 -1;38424 -1;37241 -1;37361 -1;38939 -1;39081 -1;41139 -1;41179 -1;41248 -1;41339 -1;41251 -1;41342 -1;41397 -1;41454 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09702 B11712.83;24234 B11712.140;25003 B11712.88;28301 B11712.118;28624 B11712.89;28304 B11712.133;28629 B11712.90;31363 B11712.119;31498 B11712.91;32615 B11712.141;35051 B11712.96;37239 B11712.122;37357 B11712.97;38314 B11712.135;38421 B11712.98;38937 B11712.123;39077 B11712.99;32638 B11712.142;35065 B11712.104;38319 B11712.126;38424 B11712.105;37241 B11712.150;37361 B11712.106;38939 B11712.127;39081 B11712.107;41139 B11712.154;41179 B11712.112;41248 B11712.130;41339 B11712.113;41251 B11712.139;41342 B11712.114;41397 B11712.131;41454 B11712.115"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09699 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-867897) 67108864, degreeTerms% "09699 1;09701 -1;25739 -1;27571 -1;27326 -1;29185 -1;28319 -1;31683 -1;29251 -1;31829 -1;32615 -1;35051 -1;37239 -1;37357 -1;38314 -1;38421 -1;38937 -1;39077 -1;37038 -1;38813 -1;37297 -1;39007 -1;37277 -1;38984 -1;37562 -1;39843 -1;41139 -1;41179 -1;41248 -1;41339 -1;41251 -1;41342 -1;41397 -1;41454 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09701 B11712.83;25739 B11712.144;27571 B11712.92;27326 B11712.149;29185 B11712.93;28319 B11712.134;31683 B11712.94;29251 B11712.121;31829 B11712.95;32615 B11712.141;35051 B11712.96;37239 B11712.122;37357 B11712.97;38314 B11712.135;38421 B11712.98;38937 B11712.123;39077 B11712.99;37038 B11712.159;38813 B11712.161;37297 B11712.128;39007 B11712.109;37277 B11712.138;38984 B11712.110;37562 B11712.165;39843 B11712.162;41139 B11712.154;41179 B11712.112;41248 B11712.130;41339 B11712.113;41251 B11712.139;41342 B11712.114;41397 B11712.131;41454 B11712.115"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09699 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-185465) 8388608, degreeTerms% "09699 1;09700 -1;25775 -1;27591 -1;28356 -1;31670 -1;27320 -1;29171 -1;29231 -1;31806 -1;32638 -1;35065 -1;38319 -1;38424 -1;37241 -1;37361 -1;38939 -1;39081 -1;37038 -1;38813 -1;37297 -1;39007 -1;37277 -1;38984 -1;37562 -1;39843 -1;41139 -1;41179 -1;41248 -1;41339 -1;41251 -1;41342 -1;41397 -1;41454 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09700 B11712.83;25775 B11712.146;27591 B11712.100;28356 B11712.124;31670 B11712.101;27320 B11712.136;29171 B11712.102;29231 B11712.125;31806 B11712.103;32638 B11712.142;35065 B11712.104;38319 B11712.126;38424 B11712.105;37241 B11712.150;37361 B11712.106;38939 B11712.127;39081 B11712.107;37038 B11712.159;38813 B11712.161;37297 B11712.128;39007 B11712.109;37277 B11712.138;38984 B11712.110;37562 B11712.165;39843 B11712.162;41139 B11712.154;41179 B11712.112;41248 B11712.130;41339 B11712.113;41251 B11712.139;41342 B11712.114;41397 B11712.131;41454 B11712.115"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09706 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (2208359) 67108864, degreeTerms% "09706 1;09712 -1;18271 -1;20194 -1;20202 -1;21161 -1;25008 -1;28633 -1;28648 -1;31507 -1;27595 -1;29158 -1;31659 -1;31792 -1;35074 -1;37373 -1;38428 -1;39095 -1;27609 -1;31695 -1;29200 -1;31844 -1;35078 -1;38440 -1;37391 -1;39120 -1;38816 -1;38987 -1;39011 -1;39844 -1;41180 -1;41345 -1;41352 -1;41455 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09712 B11712.83;18271 B11712.84;20194 B11712.85;20202 B11712.86;21161 B11712.87;25008 B11712.88;28633 B11712.89;28648 B11712.90;31507 B11712.91;27595 B11712.92;29158 B11712.93;31659 B11712.94;31792 B11712.95;35074 B11712.96;37373 B11712.97;38428 B11712.98;39095 B11712.99;27609 B11712.100;31695 B11712.101;29200 B11712.102;31844 B11712.103;35078 B11712.104;38440 B11712.105;37391 B11712.106;39120 B11712.107;38816 B11712.108;38987 B11712.109;39011 B11712.110;39844 B11712.111;41180 B11712.112;41345 B11712.113;41352 B11712.114;41455 B11712.115"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09706 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-699725) 67108864, degreeTerms% "09706 1;09711 -1;18642 -1;20194 -1;20428 -1;21161 -1;28287 -1;28633 -1;31365 -1;31507 -1;27309 -1;29158 -1;29233 -1;31792 -1;37230 -1;37373 -1;38929 -1;39095 -1;28339 -1;31695 -1;29259 -1;31844 -1;38343 -1;38440 -1;38952 -1;39120 -1;37280 -1;38987 -1;37563 -1;39844 -1;41254 -1;41345 -1;41398 -1;41455 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09711 B11712.83;18642 B11712.116;20194 B11712.85;20428 B11712.117;21161 B11712.87;28287 B11712.151;28633 B11712.89;31365 B11712.119;31507 B11712.91;27309 B11712.149;29158 B11712.93;29233 B11712.121;31792 B11712.95;37230 B11712.152;37373 B11712.97;38929 B11712.153;39095 B11712.99;28339 B11712.124;31695 B11712.101;29259 B11712.125;31844 B11712.103;38343 B11712.126;38440 B11712.105;38952 B11712.164;39120 B11712.107;37280 B11712.128;38987 B11712.109;37563 B11712.129;39844 B11712.111;41254 B11712.130;41345 B11712.113;41398 B11712.131;41455 B11712.115"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09706 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-837363) 67108864, degreeTerms% "09706 1;09710 -1;18677 -1;20202 -1;20428 -1;21161 -1;28308 -1;28648 -1;31365 -1;31507 -1;28357 -1;31659 -1;29233 -1;31792 -1;38325 -1;38428 -1;38929 -1;39095 -1;27334 -1;29200 -1;29259 -1;31844 -1;37248 -1;37391 -1;38952 -1;39120 -1;37301 -1;39011 -1;37563 -1;39844 -1;41261 -1;41352 -1;41398 -1;41455 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09710 B11712.83;18677 B11712.132;20202 B11712.86;20428 B11712.117;21161 B11712.87;28308 B11712.133;28648 B11712.90;31365 B11712.119;31507 B11712.91;28357 B11712.134;31659 B11712.94;29233 B11712.121;31792 B11712.95;38325 B11712.135;38428 B11712.98;38929 B11712.153;39095 B11712.99;27334 B11712.136;29200 B11712.102;29259 B11712.125;31844 B11712.103;37248 B11712.150;37391 B11712.106;38952 B11712.164;39120 B11712.107;37301 B11712.138;39011 B11712.110;37563 B11712.129;39844 B11712.111;41261 B11712.139;41352 B11712.114;41398 B11712.131;41455 B11712.115"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11824
end
