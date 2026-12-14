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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows12288
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791
public import ENReplay.Keys.P019
public import ENReplay.Keys.P033
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P061
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import ENReplay.Keys.P069

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows12416

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10326 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-5626537) 67108864, degreeTerms% "10326 1;10329 -1;25650 -1;27312 -1;27818 -1;29371 -1;27859 -1;29382 -1;31741 -1;31909 -1;29703 -1;37264 -1;35689 -1;37607 -1;39137 -1;39462 -1;39904 -1;40033 -1;29725 -1;37284 -1;39149 -1;39474 -1;35718 -1;37636 -1;39914 -1;40048 -1;36144 -1;42076 -1;42094 -1;42198 -1;42122 -1;42206 -1;42261 -1;42321 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10329 B12288.220;25650 B12288.208;27312 B12288.164;27818 B12288.194;29371 B12288.165;27859 B12288.209;29382 B12288.166;31741 B12288.195;31909 B12288.167;29703 B12288.210;37264 B12288.172;35689 B12288.198;37607 B12288.228;39137 B12288.211;39462 B12288.174;39904 B12288.199;40033 B12288.175;29725 B12288.212;37284 B12288.180;39149 B12288.202;39474 B12288.181;35718 B12288.213;37636 B12288.182;39914 B12288.203;40048 B12288.183;36144 B12288.214;42076 B12288.188;42094 B12288.206;42198 B12288.189;42122 B12288.215;42206 B12288.190;42261 B12288.207;42321 B12288.191"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10326 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-937347) 67108864, degreeTerms% "10326 1;10328 -1;26064 -1;28538 -1;27938 -1;29994 -1;32591 -1;32857 -1;33397 -1;34043 -1;29703 -1;37264 -1;35689 -1;37607 -1;39137 -1;39462 -1;39904 -1;40033 -1;33319 -1;40966 -1;41123 -1;41203 -1;41132 -1;41227 -1;41910 -1;41946 -1;36144 -1;42076 -1;42094 -1;42198 -1;42122 -1;42206 -1;42261 -1;42321 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10328 B12288.220;26064 B12288.216;28538 B12288.168;27938 B12288.229;29994 B12288.169;32591 B12288.217;32857 B12288.170;33397 B12288.197;34043 B12288.171;29703 B12288.210;37264 B12288.172;35689 B12288.198;37607 B12288.228;39137 B12288.211;39462 B12288.174;39904 B12288.199;40033 B12288.175;33319 B12288.218;40966 B12288.184;41123 B12288.239;41203 B12288.185;41132 B12288.224;41227 B12288.186;41910 B12288.221;41946 B12288.187;36144 B12288.214;42076 B12288.188;42094 B12288.206;42198 B12288.189;42122 B12288.215;42206 B12288.190;42261 B12288.207;42321 B12288.191"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10326 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (2668123) 67108864, degreeTerms% "10326 1;10327 -1;26104 -1;28566 -1;32612 -1;32876 -1;27963 -1;30018 -1;33428 -1;34066 -1;29725 -1;37284 -1;39149 -1;39474 -1;35718 -1;37636 -1;39914 -1;40048 -1;33319 -1;40966 -1;41123 -1;41203 -1;41132 -1;41227 -1;41910 -1;41946 -1;36144 -1;42076 -1;42094 -1;42198 -1;42122 -1;42206 -1;42261 -1;42321 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10327 B12288.220;26104 B12288.225;28566 B12288.176;32612 B12288.200;32876 B12288.177;27963 B12288.223;30018 B12288.178;33428 B12288.201;34066 B12288.179;29725 B12288.212;37284 B12288.180;39149 B12288.202;39474 B12288.181;35718 B12288.213;37636 B12288.182;39914 B12288.203;40048 B12288.183;33319 B12288.218;40966 B12288.184;41123 B12288.239;41203 B12288.185;41132 B12288.224;41227 B12288.186;41910 B12288.221;41946 B12288.187;36144 B12288.214;42076 B12288.188;42094 B12288.206;42198 B12288.189;42122 B12288.215;42206 B12288.190;42261 B12288.207;42321 B12288.191"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10333 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-901089) 16777216, degreeTerms% "10333 1;10339 -1;18720 -1;20475 -1;20485 -1;21286 -1;27316 -1;29373 -1;29383 -1;31910 -1;28539 -1;29995 -1;32858 -1;34044 -1;37266 -1;37627 -1;39463 -1;40034 -1;28564 -1;32875 -1;30017 -1;34065 -1;37286 -1;39475 -1;37637 -1;40049 -1;40965 -1;41204 -1;41226 -1;41947 -1;42077 -1;42199 -1;42207 -1;42322 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10339 B12288.220;18720 B12288.160;20475 B12288.161;20485 B12288.162;21286 B12288.163;27316 B12288.164;29373 B12288.165;29383 B12288.166;31910 B12288.167;28539 B12288.168;29995 B12288.169;32858 B12288.170;34044 B12288.171;37266 B12288.172;37627 B12288.173;39463 B12288.174;40034 B12288.175;28564 B12288.176;32875 B12288.177;30017 B12288.178;34065 B12288.179;37286 B12288.180;39475 B12288.181;37637 B12288.182;40049 B12288.183;40965 B12288.184;41204 B12288.185;41226 B12288.186;41947 B12288.187;42077 B12288.188;42199 B12288.189;42207 B12288.190;42322 B12288.191"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10333 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (44311) 8388608, degreeTerms% "10333 1;10338 -1;19118 -1;20475 -1;21120 -1;21286 -1;27842 -1;29373 -1;31743 -1;31910 -1;27946 -1;29995 -1;33405 -1;34044 -1;35696 -1;37627 -1;39905 -1;40034 -1;32610 -1;32875 -1;33426 -1;34065 -1;39150 -1;39475 -1;39915 -1;40049 -1;41123 -1;41204 -1;41910 -1;41947 -1;42125 -1;42199 -1;42262 -1;42322 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10338 B12288.220;19118 B12288.192;20475 B12288.161;21120 B12288.193;21286 B12288.163;27842 B12288.194;29373 B12288.165;31743 B12288.195;31910 B12288.167;27946 B12288.229;29995 B12288.169;33405 B12288.197;34044 B12288.171;35696 B12288.198;37627 B12288.173;39905 B12288.199;40034 B12288.175;32610 B12288.200;32875 B12288.177;33426 B12288.201;34065 B12288.179;39150 B12288.202;39475 B12288.181;39915 B12288.203;40049 B12288.183;41123 B12288.233;41204 B12288.185;41910 B12288.234;41947 B12288.187;42125 B12288.206;42199 B12288.189;42262 B12288.207;42322 B12288.191"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10333 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-739665) 67108864, degreeTerms% "10333 1;10337 -1;19139 -1;20485 -1;21120 -1;21286 -1;27861 -1;29383 -1;31743 -1;31910 -1;32592 -1;32858 -1;33405 -1;34044 -1;39138 -1;39463 -1;39905 -1;40034 -1;27959 -1;30017 -1;33426 -1;34065 -1;35724 -1;37637 -1;39915 -1;40049 -1;41131 -1;41226 -1;41910 -1;41947 -1;42129 -1;42207 -1;42262 -1;42322 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10337 B12288.220;19139 B12288.222;20485 B12288.162;21120 B12288.193;21286 B12288.163;27861 B12288.209;29383 B12288.166;31743 B12288.195;31910 B12288.167;32592 B12288.217;32858 B12288.170;33405 B12288.197;34044 B12288.171;39138 B12288.211;39463 B12288.174;39905 B12288.199;40034 B12288.175;27959 B12288.240;30017 B12288.178;33426 B12288.201;34065 B12288.179;35724 B12288.213;37637 B12288.182;39915 B12288.203;40049 B12288.183;41131 B12288.230;41226 B12288.186;41910 B12288.234;41947 B12288.187;42129 B12288.236;42207 B12288.190;42262 B12288.207;42322 B12288.191"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10333 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-10795413) 67108864, degreeTerms% "10333 1;10336 -1;25662 -1;27316 -1;27842 -1;29373 -1;27861 -1;29383 -1;31743 -1;31910 -1;29736 -1;37266 -1;35696 -1;37627 -1;39138 -1;39463 -1;39905 -1;40034 -1;29743 -1;37286 -1;39150 -1;39475 -1;35724 -1;37637 -1;39915 -1;40049 -1;36157 -1;42077 -1;42125 -1;42199 -1;42129 -1;42207 -1;42262 -1;42322 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10336 B12288.220;25662 B12288.208;27316 B12288.164;27842 B12288.194;29373 B12288.165;27861 B12288.209;29383 B12288.166;31743 B12288.195;31910 B12288.167;29736 B12288.210;37266 B12288.172;35696 B12288.198;37627 B12288.173;39138 B12288.211;39463 B12288.174;39905 B12288.199;40034 B12288.175;29743 B12288.212;37286 B12288.180;39150 B12288.202;39475 B12288.181;35724 B12288.213;37637 B12288.182;39915 B12288.203;40049 B12288.183;36157 B12288.231;42077 B12288.188;42125 B12288.206;42199 B12288.189;42129 B12288.236;42207 B12288.190;42262 B12288.207;42322 B12288.191"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10333 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (2159177) 33554432, degreeTerms% "10333 1;10335 -1;26065 -1;28539 -1;27946 -1;29995 -1;32592 -1;32858 -1;33405 -1;34044 -1;29736 -1;37266 -1;35696 -1;37627 -1;39138 -1;39463 -1;39905 -1;40034 -1;33309 -1;40965 -1;41123 -1;41204 -1;41131 -1;41226 -1;41910 -1;41947 -1;36157 -1;42077 -1;42125 -1;42199 -1;42129 -1;42207 -1;42262 -1;42322 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10335 B12288.220;26065 B12288.216;28539 B12288.168;27946 B12288.229;29995 B12288.169;32592 B12288.217;32858 B12288.170;33405 B12288.197;34044 B12288.171;29736 B12288.210;37266 B12288.172;35696 B12288.198;37627 B12288.173;39138 B12288.211;39463 B12288.174;39905 B12288.199;40034 B12288.175;33309 B12288.232;40965 B12288.184;41123 B12288.233;41204 B12288.185;41131 B12288.230;41226 B12288.186;41910 B12288.234;41947 B12288.187;36157 B12288.231;42077 B12288.188;42125 B12288.206;42199 B12288.189;42129 B12288.236;42207 B12288.190;42262 B12288.207;42322 B12288.191"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10333 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (8231) 33554432, degreeTerms% "10333 1;10334 -1;26077 -1;28564 -1;32610 -1;32875 -1;27959 -1;30017 -1;33426 -1;34065 -1;29743 -1;37286 -1;39150 -1;39475 -1;35724 -1;37637 -1;39915 -1;40049 -1;33309 -1;40965 -1;41123 -1;41204 -1;41131 -1;41226 -1;41910 -1;41947 -1;36157 -1;42077 -1;42125 -1;42199 -1;42129 -1;42207 -1;42262 -1;42322 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10334 B12288.220;26077 B12288.225;28564 B12288.176;32610 B12288.200;32875 B12288.177;27959 B12288.240;30017 B12288.178;33426 B12288.201;34065 B12288.179;29743 B12288.212;37286 B12288.180;39150 B12288.202;39475 B12288.181;35724 B12288.213;37637 B12288.182;39915 B12288.203;40049 B12288.183;33309 B12288.232;40965 B12288.184;41123 B12288.233;41204 B12288.185;41131 B12288.230;41226 B12288.186;41910 B12288.234;41947 B12288.187;36157 B12288.231;42077 B12288.188;42125 B12288.206;42199 B12288.189;42129 B12288.236;42207 B12288.190;42262 B12288.207;42322 B12288.191"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10340 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1262947) 16777216, degreeTerms% "10340 1;10346 -1;18721 -1;20476 -1;20481 -1;21287 -1;27313 -1;29374 -1;29379 -1;31911 -1;28542 -1;29997 -1;32861 -1;34047 -1;37267 -1;37630 -1;39465 -1;40038 -1;28562 -1;32873 -1;30004 -1;34062 -1;37281 -1;39471 -1;37609 -1;40043 -1;40968 -1;41208 -1;41222 -1;41948 -1;42078 -1;42200 -1;42204 -1;42323 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10346 B12288.220;18721 B12288.160;20476 B12288.161;20481 B12288.162;21287 B12288.163;27313 B12288.164;29374 B12288.165;29379 B12288.166;31911 B12288.167;28542 B12288.168;29997 B12288.169;32861 B12288.170;34047 B12288.171;37267 B12288.172;37630 B12288.173;39465 B12288.174;40038 B12288.175;28562 B12288.176;32873 B12288.177;30004 B12288.227;34062 B12288.179;37281 B12288.180;39471 B12288.181;37609 B12288.238;40043 B12288.183;40968 B12288.184;41208 B12288.185;41222 B12288.186;41948 B12288.187;42078 B12288.188;42200 B12288.189;42204 B12288.190;42323 B12288.191"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10340 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (7562551) 67108864, degreeTerms% "10340 1;10345 -1;19135 -1;20476 -1;21114 -1;21287 -1;27855 -1;29374 -1;31744 -1;31911 -1;27955 -1;29997 -1;33417 -1;34047 -1;35715 -1;37630 -1;39907 -1;40038 -1;32608 -1;32873 -1;33399 -1;34062 -1;39146 -1;39471 -1;39911 -1;40043 -1;41124 -1;41208 -1;41913 -1;41948 -1;42117 -1;42200 -1;42263 -1;42323 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10345 B12288.220;19135 B12288.192;20476 B12288.161;21114 B12288.241;21287 B12288.163;27855 B12288.194;29374 B12288.165;31744 B12288.195;31911 B12288.167;27955 B12288.196;29997 B12288.169;33417 B12288.197;34047 B12288.171;35715 B12288.198;37630 B12288.173;39907 B12288.199;40038 B12288.175;32608 B12288.200;32873 B12288.177;33399 B12288.201;34062 B12288.179;39146 B12288.202;39471 B12288.181;39911 B12288.203;40043 B12288.183;41124 B12288.239;41208 B12288.185;41913 B12288.234;41948 B12288.187;42117 B12288.206;42200 B12288.189;42263 B12288.207;42323 B12288.191"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10340 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1037565) 67108864, degreeTerms% "10340 1;10344 -1;19112 -1;20481 -1;21114 -1;21287 -1;27819 -1;29379 -1;31744 -1;31911 -1;32595 -1;32861 -1;33417 -1;34047 -1;39140 -1;39465 -1;39907 -1;40038 -1;27942 -1;30004 -1;33399 -1;34062 -1;35691 -1;37609 -1;39911 -1;40043 -1;41130 -1;41222 -1;41913 -1;41948 -1;42100 -1;42204 -1;42263 -1;42323 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10344 B12288.220;19112 B12288.222;20481 B12288.162;21114 B12288.241;21287 B12288.163;27819 B12288.209;29379 B12288.166;31744 B12288.195;31911 B12288.167;32595 B12288.217;32861 B12288.170;33417 B12288.197;34047 B12288.171;39140 B12288.211;39465 B12288.174;39907 B12288.199;40038 B12288.175;27942 B12288.240;30004 B12288.227;33399 B12288.201;34062 B12288.179;35691 B12288.213;37609 B12288.238;39911 B12288.203;40043 B12288.183;41130 B12288.224;41222 B12288.186;41913 B12288.234;41948 B12288.187;42100 B12288.215;42204 B12288.190;42263 B12288.207;42323 B12288.191"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10340 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3567029) 33554432, degreeTerms% "10340 1;10343 -1;25651 -1;27313 -1;27855 -1;29374 -1;27819 -1;29379 -1;31744 -1;31911 -1;29720 -1;37267 -1;35715 -1;37630 -1;39140 -1;39465 -1;39907 -1;40038 -1;29708 -1;37281 -1;39146 -1;39471 -1;35691 -1;37609 -1;39911 -1;40043 -1;36146 -1;42078 -1;42117 -1;42200 -1;42100 -1;42204 -1;42263 -1;42323 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10343 B12288.220;25651 B12288.242;27313 B12288.164;27855 B12288.194;29374 B12288.165;27819 B12288.209;29379 B12288.166;31744 B12288.195;31911 B12288.167;29720 B12288.210;37267 B12288.172;35715 B12288.198;37630 B12288.173;39140 B12288.211;39465 B12288.174;39907 B12288.199;40038 B12288.175;29708 B12288.212;37281 B12288.180;39146 B12288.202;39471 B12288.181;35691 B12288.213;37609 B12288.238;39911 B12288.203;40043 B12288.183;36146 B12288.231;42078 B12288.188;42117 B12288.206;42200 B12288.189;42100 B12288.215;42204 B12288.190;42263 B12288.207;42323 B12288.191"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10340 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (825581) 67108864, degreeTerms% "10340 1;10342 -1;26068 -1;28542 -1;27955 -1;29997 -1;32595 -1;32861 -1;33417 -1;34047 -1;29720 -1;37267 -1;35715 -1;37630 -1;39140 -1;39465 -1;39907 -1;40038 -1;33320 -1;40968 -1;41124 -1;41208 -1;41130 -1;41222 -1;41913 -1;41948 -1;36146 -1;42078 -1;42117 -1;42200 -1;42100 -1;42204 -1;42263 -1;42323 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10342 B12288.220;26068 B12288.216;28542 B12288.168;27955 B12288.196;29997 B12288.169;32595 B12288.217;32861 B12288.170;33417 B12288.197;34047 B12288.171;29720 B12288.210;37267 B12288.172;35715 B12288.198;37630 B12288.173;39140 B12288.211;39465 B12288.174;39907 B12288.199;40038 B12288.175;33320 B12288.218;40968 B12288.184;41124 B12288.239;41208 B12288.185;41130 B12288.224;41222 B12288.186;41913 B12288.234;41948 B12288.187;36146 B12288.231;42078 B12288.188;42117 B12288.206;42200 B12288.189;42100 B12288.215;42204 B12288.190;42263 B12288.207;42323 B12288.191"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10340 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2526041) 33554432, degreeTerms% "10340 1;10341 -1;26090 -1;28562 -1;32608 -1;32873 -1;27942 -1;30004 -1;33399 -1;34062 -1;29708 -1;37281 -1;39146 -1;39471 -1;35691 -1;37609 -1;39911 -1;40043 -1;33320 -1;40968 -1;41124 -1;41208 -1;41130 -1;41222 -1;41913 -1;41948 -1;36146 -1;42078 -1;42117 -1;42200 -1;42100 -1;42204 -1;42263 -1;42323 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10341 B12288.220;26090 B12288.225;28562 B12288.176;32608 B12288.200;32873 B12288.177;27942 B12288.240;30004 B12288.227;33399 B12288.201;34062 B12288.179;29708 B12288.212;37281 B12288.180;39146 B12288.202;39471 B12288.181;35691 B12288.213;37609 B12288.238;39911 B12288.203;40043 B12288.183;33320 B12288.218;40968 B12288.184;41124 B12288.239;41208 B12288.185;41130 B12288.224;41222 B12288.186;41913 B12288.234;41948 B12288.187;36146 B12288.231;42078 B12288.188;42117 B12288.206;42200 B12288.189;42100 B12288.215;42204 B12288.190;42263 B12288.207;42323 B12288.191"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10347 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-232135) 4194304, degreeTerms% "10347 1;10353 -1;18722 -1;20477 -1;20482 -1;21288 -1;27317 -1;29375 -1;29381 -1;31912 -1;28540 -1;29996 -1;32859 -1;34046 -1;37269 -1;37631 -1;39466 -1;40039 -1;28563 -1;32874 -1;30016 -1;34063 -1;37283 -1;39472 -1;37633 -1;40044 -1;40967 -1;41207 -1;41223 -1;41949 -1;42079 -1;42201 -1;42205 -1;42324 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10353 B12288.220;18722 B12288.160;20477 B12288.161;20482 B12288.162;21288 B12288.163;27317 B12288.164;29375 B12288.165;29381 B12288.166;31912 B12288.167;28540 B12288.168;29996 B12288.169;32859 B12288.170;34046 B12288.171;37269 B12288.172;37631 B12288.173;39466 B12288.174;40039 B12288.175;28563 B12288.176;32874 B12288.177;30016 B12288.178;34063 B12288.179;37283 B12288.180;39472 B12288.181;37633 B12288.182;40044 B12288.183;40967 B12288.184;41207 B12288.185;41223 B12288.186;41949 B12288.187;42079 B12288.188;42201 B12288.189;42205 B12288.190;42324 B12288.191"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12416
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12432

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10347 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1137421) 67108864, degreeTerms% "10347 1;10352 -1;19136 -1;20477 -1;21121 -1;21288 -1;27857 -1;29375 -1;31746 -1;31912 -1;27953 -1;29996 -1;33415 -1;34046 -1;35720 -1;37631 -1;39908 -1;40039 -1;32609 -1;32874 -1;33407 -1;34063 -1;39147 -1;39472 -1;39912 -1;40044 -1;41122 -1;41207 -1;41912 -1;41949 -1;42124 -1;42201 -1;42264 -1;42324 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10352 B12288.220;19136 B12288.192;20477 B12288.161;21121 B12288.241;21288 B12288.163;27857 B12288.194;29375 B12288.165;31746 B12288.195;31912 B12288.167;27953 B12288.229;29996 B12288.169;33415 B12288.197;34046 B12288.171;35720 B12288.198;37631 B12288.173;39908 B12288.199;40039 B12288.175;32609 B12288.200;32874 B12288.177;33407 B12288.201;34063 B12288.179;39147 B12288.202;39472 B12288.181;39912 B12288.203;40044 B12288.183;41122 B12288.233;41207 B12288.185;41912 B12288.234;41949 B12288.187;42124 B12288.206;42201 B12288.189;42264 B12288.207;42324 B12288.191"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10347 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2873163) 67108864, degreeTerms% "10347 1;10351 -1;19119 -1;20482 -1;21121 -1;21288 -1;27843 -1;29381 -1;31746 -1;31912 -1;32593 -1;32859 -1;33415 -1;34046 -1;39141 -1;39466 -1;39908 -1;40039 -1;27950 -1;30016 -1;33407 -1;34063 -1;35698 -1;37633 -1;39912 -1;40044 -1;41129 -1;41223 -1;41912 -1;41949 -1;42128 -1;42205 -1;42264 -1;42324 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10351 B12288.220;19119 B12288.222;20482 B12288.162;21121 B12288.241;21288 B12288.163;27843 B12288.209;29381 B12288.166;31746 B12288.195;31912 B12288.167;32593 B12288.217;32859 B12288.170;33415 B12288.197;34046 B12288.171;39141 B12288.211;39466 B12288.174;39908 B12288.199;40039 B12288.175;27950 B12288.240;30016 B12288.178;33407 B12288.201;34063 B12288.179;35698 B12288.213;37633 B12288.182;39912 B12288.203;40044 B12288.183;41129 B12288.224;41223 B12288.186;41912 B12288.234;41949 B12288.187;42128 B12288.236;42205 B12288.190;42264 B12288.207;42324 B12288.191"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10347 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-4427837) 33554432, degreeTerms% "10347 1;10350 -1;25663 -1;27317 -1;27857 -1;29375 -1;27843 -1;29381 -1;31746 -1;31912 -1;29734 -1;37269 -1;35720 -1;37631 -1;39141 -1;39466 -1;39908 -1;40039 -1;29750 -1;37283 -1;39147 -1;39472 -1;35698 -1;37633 -1;39912 -1;40044 -1;36155 -1;42079 -1;42124 -1;42201 -1;42128 -1;42205 -1;42264 -1;42324 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10350 B12288.220;25663 B12288.208;27317 B12288.164;27857 B12288.194;29375 B12288.165;27843 B12288.209;29381 B12288.166;31746 B12288.195;31912 B12288.167;29734 B12288.210;37269 B12288.172;35720 B12288.198;37631 B12288.173;39141 B12288.211;39466 B12288.174;39908 B12288.199;40039 B12288.175;29750 B12288.212;37283 B12288.180;39147 B12288.202;39472 B12288.181;35698 B12288.213;37633 B12288.182;39912 B12288.203;40044 B12288.183;36155 B12288.214;42079 B12288.188;42124 B12288.206;42201 B12288.189;42128 B12288.236;42205 B12288.190;42264 B12288.207;42324 B12288.191"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10347 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (2552231) 67108864, degreeTerms% "10347 1;10349 -1;26062 -1;28540 -1;27953 -1;29996 -1;32593 -1;32859 -1;33415 -1;34046 -1;29734 -1;37269 -1;35720 -1;37631 -1;39141 -1;39466 -1;39908 -1;40039 -1;33306 -1;40967 -1;41122 -1;41207 -1;41129 -1;41223 -1;41912 -1;41949 -1;36155 -1;42079 -1;42124 -1;42201 -1;42128 -1;42205 -1;42264 -1;42324 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10349 B12288.220;26062 B12288.216;28540 B12288.168;27953 B12288.229;29996 B12288.169;32593 B12288.217;32859 B12288.170;33415 B12288.197;34046 B12288.171;29734 B12288.210;37269 B12288.172;35720 B12288.198;37631 B12288.173;39141 B12288.211;39466 B12288.174;39908 B12288.199;40039 B12288.175;33306 B12288.218;40967 B12288.184;41122 B12288.233;41207 B12288.185;41129 B12288.224;41223 B12288.186;41912 B12288.234;41949 B12288.187;36155 B12288.214;42079 B12288.188;42124 B12288.206;42201 B12288.189;42128 B12288.236;42205 B12288.190;42264 B12288.207;42324 B12288.191"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10347 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (2158053) 67108864, degreeTerms% "10347 1;10348 -1;26095 -1;28563 -1;32609 -1;32874 -1;27950 -1;30016 -1;33407 -1;34063 -1;29750 -1;37283 -1;39147 -1;39472 -1;35698 -1;37633 -1;39912 -1;40044 -1;33306 -1;40967 -1;41122 -1;41207 -1;41129 -1;41223 -1;41912 -1;41949 -1;36155 -1;42079 -1;42124 -1;42201 -1;42128 -1;42205 -1;42264 -1;42324 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10348 B12288.220;26095 B12288.225;28563 B12288.176;32609 B12288.200;32874 B12288.177;27950 B12288.240;30016 B12288.178;33407 B12288.201;34063 B12288.179;29750 B12288.212;37283 B12288.180;39147 B12288.202;39472 B12288.181;35698 B12288.213;37633 B12288.182;39912 B12288.203;40044 B12288.183;33306 B12288.218;40967 B12288.184;41122 B12288.233;41207 B12288.185;41129 B12288.224;41223 B12288.186;41912 B12288.234;41949 B12288.187;36155 B12288.214;42079 B12288.188;42124 B12288.206;42201 B12288.189;42128 B12288.236;42205 B12288.190;42264 B12288.207;42324 B12288.191"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10354 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1399135) 67108864, degreeTerms% "10354 1;10358 -1;18727 -1;20486 -2;21289 -1;27332 -1;29385 -2;31914 -1;28567 -2;29988 -2;32878 -2;34068 -2;37295 -2;37624 -2;39478 -2;40059 -2;40976 -1;41236 -2;41966 -1;42080 -1;42208 -2;42325 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10358 B12288.159;18727 B12288.160;20486 B12288.161;20486 B12288.162;21289 B12288.163;27332 B12288.164;29385 B12288.165;29385 B12288.166;31914 B12288.167;28567 B12288.168;29988 B12288.226;32878 B12288.170;34068 B12288.171;37295 B12288.172;37624 B12288.228;39478 B12288.174;40059 B12288.175;28567 B12288.176;32878 B12288.177;29988 B12288.227;34068 B12288.179;37295 B12288.180;39478 B12288.181;37624 B12288.238;40059 B12288.183;40976 B12288.184;41236 B12288.185;41236 B12288.186;41966 B12288.187;42080 B12288.188;42208 B12288.189;42208 B12288.190;42325 B12288.191"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10354 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-150749) 67108864, degreeTerms% "10354 1;10357 -1;19098 -1;20486 -1;21100 -1;21289 -1;27823 -1;29385 -1;31748 -1;31914 -1;27934 -1;29988 -1;33374 -2;34068 -2;35699 -1;37624 -1;39916 -2;40059 -2;32614 -1;32878 -1;39153 -1;39478 -1;41135 -1;41236 -1;41914 -1;41966 -1;42130 -1;42208 -1;42265 -1;42325 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10357 B12288.159;19098 B12288.192;20486 B12288.161;21100 B12288.193;21289 B12288.163;27823 B12288.194;29385 B12288.165;31748 B12288.195;31914 B12288.167;27934 B12288.196;29988 B12288.226;33374 B12288.197;34068 B12288.171;35699 B12288.198;37624 B12288.228;39916 B12288.199;40059 B12288.175;32614 B12288.200;32878 B12288.177;33374 B12288.201;34068 B12288.179;39153 B12288.202;39478 B12288.181;39916 B12288.203;40059 B12288.183;41135 B12288.237;41236 B12288.185;41914 B12288.234;41966 B12288.187;42130 B12288.235;42208 B12288.189;42265 B12288.207;42325 B12288.191"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10354 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-150749) 67108864, degreeTerms% "10354 1;10357 -1;19098 -1;20486 -1;21100 -1;21289 -1;27823 -1;29385 -1;31748 -1;31914 -1;32614 -1;32878 -1;33374 -2;34068 -2;39153 -1;39478 -1;39916 -2;40059 -2;27934 -1;29988 -1;35699 -1;37624 -1;41135 -1;41236 -1;41914 -1;41966 -1;42130 -1;42208 -1;42265 -1;42325 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10357 B12288.159;19098 B12288.192;20486 B12288.161;21100 B12288.193;21289 B12288.163;27823 B12288.194;29385 B12288.165;31748 B12288.195;31914 B12288.167;27934 B12288.196;29988 B12288.226;33374 B12288.197;34068 B12288.171;35699 B12288.198;37624 B12288.228;39916 B12288.199;40059 B12288.175;32614 B12288.200;32878 B12288.177;33374 B12288.201;34068 B12288.179;39153 B12288.202;39478 B12288.181;39916 B12288.203;40059 B12288.183;41135 B12288.237;41236 B12288.185;41914 B12288.234;41966 B12288.187;42130 B12288.235;42208 B12288.189;42265 B12288.207;42325 B12288.191"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10354 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-979) 65536, degreeTerms% "10354 1;10356 -1;25664 -1;27332 -1;27823 -2;29385 -2;31748 -1;31914 -1;29751 -2;37295 -2;35699 -2;37624 -2;39153 -2;39478 -2;39916 -2;40059 -2;36164 -1;42080 -1;42130 -2;42208 -2;42265 -1;42325 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10356 B12288.159;25664 B12288.208;27332 B12288.164;27823 B12288.194;29385 B12288.165;27823 B12288.209;29385 B12288.166;31748 B12288.195;31914 B12288.167;29751 B12288.210;37295 B12288.172;35699 B12288.198;37624 B12288.228;39153 B12288.211;39478 B12288.174;39916 B12288.199;40059 B12288.175;29751 B12288.212;37295 B12288.180;39153 B12288.202;39478 B12288.181;35699 B12288.213;37624 B12288.238;39916 B12288.203;40059 B12288.183;36164 B12288.214;42080 B12288.188;42130 B12288.235;42208 B12288.189;42130 B12288.236;42208 B12288.190;42265 B12288.207;42325 B12288.191"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10354 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (669877) 33554432, degreeTerms% "10354 1;10355 -1;26096 -1;28567 -1;27934 -1;29988 -1;32614 -1;32878 -1;33374 -1;34068 -1;29751 -1;37295 -1;35699 -1;37624 -1;39153 -1;39478 -1;39916 -1;40059 -1;33335 -1;40976 -1;41135 -2;41236 -2;41914 -1;41966 -1;36164 -1;42080 -1;42130 -2;42208 -2;42265 -1;42325 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10355 B12288.159;26096 B12288.216;28567 B12288.168;27934 B12288.196;29988 B12288.226;32614 B12288.217;32878 B12288.170;33374 B12288.197;34068 B12288.171;29751 B12288.210;37295 B12288.172;35699 B12288.198;37624 B12288.228;39153 B12288.211;39478 B12288.174;39916 B12288.199;40059 B12288.175;33335 B12288.218;40976 B12288.184;41135 B12288.237;41236 B12288.185;41135 B12288.224;41236 B12288.186;41914 B12288.234;41966 B12288.187;36164 B12288.214;42080 B12288.188;42130 B12288.235;42208 B12288.189;42130 B12288.236;42208 B12288.190;42265 B12288.207;42325 B12288.191"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10354 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (669877) 33554432, degreeTerms% "10354 1;10355 -1;26096 -1;28567 -1;32614 -1;32878 -1;27934 -1;29988 -1;33374 -1;34068 -1;29751 -1;37295 -1;39153 -1;39478 -1;35699 -1;37624 -1;39916 -1;40059 -1;33335 -1;40976 -1;41135 -2;41236 -2;41914 -1;41966 -1;36164 -1;42080 -1;42130 -2;42208 -2;42265 -1;42325 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10355 B12288.159;26096 B12288.216;28567 B12288.168;27934 B12288.196;29988 B12288.226;32614 B12288.217;32878 B12288.170;33374 B12288.197;34068 B12288.171;29751 B12288.210;37295 B12288.172;35699 B12288.198;37624 B12288.228;39153 B12288.211;39478 B12288.174;39916 B12288.199;40059 B12288.175;33335 B12288.218;40976 B12288.184;41135 B12288.237;41236 B12288.185;41135 B12288.224;41236 B12288.186;41914 B12288.234;41966 B12288.187;36164 B12288.214;42080 B12288.188;42130 B12288.235;42208 B12288.189;42130 B12288.236;42208 B12288.190;42265 B12288.207;42325 B12288.191"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10359 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (557457) 33554432, degreeTerms% "10359 1;10365 -1;18728 -1;20487 -1;20489 -1;21290 -1;27326 -1;29386 -1;29389 -1;31915 -1;28568 -1;29989 -1;32879 -1;34070 -1;37289 -1;37604 -1;39479 -1;40060 -1;28572 -1;32882 -1;29998 -1;34074 -1;37297 -1;39482 -1;37629 -1;40065 -1;40978 -1;41237 -1;41242 -1;41967 -1;42081 -1;42209 -1;42211 -1;42326 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10365 B12288.220;18728 B12288.160;20487 B12288.161;20489 B12288.162;21290 B12288.163;27326 B12288.164;29386 B12288.165;29389 B12288.166;31915 B12288.167;28568 B12288.168;29989 B12288.226;32879 B12288.170;34070 B12288.171;37289 B12288.172;37604 B12288.228;39479 B12288.174;40060 B12288.175;28572 B12288.176;32882 B12288.177;29998 B12288.227;34074 B12288.179;37297 B12288.180;39482 B12288.181;37629 B12288.238;40065 B12288.183;40978 B12288.184;41237 B12288.185;41242 B12288.186;41967 B12288.187;42081 B12288.188;42209 B12288.189;42211 B12288.190;42326 B12288.191"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10359 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-192947) 33554432, degreeTerms% "10359 1;10364 -1;19099 -1;20487 -1;21101 -1;21290 -1;27814 -1;29386 -1;31749 -1;31915 -1;27935 -1;29989 -1;33376 -1;34070 -1;35686 -1;37604 -1;39918 -1;40060 -1;32619 -1;32882 -1;33383 -1;34074 -1;39157 -1;39482 -1;39921 -1;40065 -1;41138 -1;41237 -1;41917 -1;41967 -1;42098 -1;42209 -1;42266 -1;42326 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10364 B12288.220;19099 B12288.192;20487 B12288.161;21101 B12288.193;21290 B12288.163;27814 B12288.194;29386 B12288.165;31749 B12288.195;31915 B12288.167;27935 B12288.196;29989 B12288.226;33376 B12288.197;34070 B12288.171;35686 B12288.198;37604 B12288.228;39918 B12288.199;40060 B12288.175;32619 B12288.200;32882 B12288.177;33383 B12288.201;34074 B12288.179;39157 B12288.202;39482 B12288.181;39921 B12288.203;40065 B12288.183;41138 B12288.239;41237 B12288.185;41917 B12288.234;41967 B12288.187;42098 B12288.206;42209 B12288.189;42266 B12288.207;42326 B12288.191"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10359 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-4805247) 67108864, degreeTerms% "10359 1;10363 -1;19105 -1;20489 -1;21101 -1;21290 -1;27829 -1;29389 -1;31749 -1;31915 -1;32615 -1;32879 -1;33376 -1;34070 -1;39154 -1;39479 -1;39918 -1;40060 -1;27943 -1;29998 -1;33383 -1;34074 -1;35702 -1;37629 -1;39921 -1;40065 -1;41139 -1;41242 -1;41917 -1;41967 -1;42120 -1;42211 -1;42266 -1;42326 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10363 B12288.220;19105 B12288.222;20489 B12288.162;21101 B12288.193;21290 B12288.163;27829 B12288.209;29389 B12288.166;31749 B12288.195;31915 B12288.167;32615 B12288.217;32879 B12288.170;33376 B12288.197;34070 B12288.171;39154 B12288.211;39479 B12288.174;39918 B12288.199;40060 B12288.175;27943 B12288.223;29998 B12288.227;33383 B12288.201;34074 B12288.179;35702 B12288.213;37629 B12288.238;39921 B12288.203;40065 B12288.183;41139 B12288.224;41242 B12288.186;41917 B12288.234;41967 B12288.187;42120 B12288.215;42211 B12288.190;42266 B12288.207;42326 B12288.191"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10359 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3796119) 67108864, degreeTerms% "10359 1;10362 -1;25652 -1;27326 -1;27814 -1;29386 -1;27829 -1;29389 -1;31749 -1;31915 -1;29707 -1;37289 -1;35686 -1;37604 -1;39154 -1;39479 -1;39918 -1;40060 -1;29724 -1;37297 -1;39157 -1;39482 -1;35702 -1;37629 -1;39921 -1;40065 -1;36147 -1;42081 -1;42098 -1;42209 -1;42120 -1;42211 -1;42266 -1;42326 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10362 B12288.220;25652 B12288.208;27326 B12288.164;27814 B12288.194;29386 B12288.165;27829 B12288.209;29389 B12288.166;31749 B12288.195;31915 B12288.167;29707 B12288.210;37289 B12288.172;35686 B12288.198;37604 B12288.228;39154 B12288.211;39479 B12288.174;39918 B12288.199;40060 B12288.175;29724 B12288.212;37297 B12288.180;39157 B12288.202;39482 B12288.181;35702 B12288.213;37629 B12288.238;39921 B12288.203;40065 B12288.183;36147 B12288.214;42081 B12288.188;42098 B12288.206;42209 B12288.189;42120 B12288.215;42211 B12288.190;42266 B12288.207;42326 B12288.191"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10359 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (5312777) 67108864, degreeTerms% "10359 1;10361 -1;26087 -1;28568 -1;27935 -1;29989 -1;32615 -1;32879 -1;33376 -1;34070 -1;29707 -1;37289 -1;35686 -1;37604 -1;39154 -1;39479 -1;39918 -1;40060 -1;33332 -1;40978 -1;41138 -1;41237 -1;41139 -1;41242 -1;41917 -1;41967 -1;36147 -1;42081 -1;42098 -1;42209 -1;42120 -1;42211 -1;42266 -1;42326 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10361 B12288.220;26087 B12288.216;28568 B12288.168;27935 B12288.196;29989 B12288.226;32615 B12288.217;32879 B12288.170;33376 B12288.197;34070 B12288.171;29707 B12288.210;37289 B12288.172;35686 B12288.198;37604 B12288.228;39154 B12288.211;39479 B12288.174;39918 B12288.199;40060 B12288.175;33332 B12288.218;40978 B12288.184;41138 B12288.239;41237 B12288.185;41139 B12288.224;41242 B12288.186;41917 B12288.234;41967 B12288.187;36147 B12288.214;42081 B12288.188;42098 B12288.206;42209 B12288.189;42120 B12288.215;42211 B12288.190;42266 B12288.207;42326 B12288.191"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12432
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12448

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10359 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (433589) 67108864, degreeTerms% "10359 1;10360 -1;26098 -1;28572 -1;32619 -1;32882 -1;27943 -1;29998 -1;33383 -1;34074 -1;29724 -1;37297 -1;39157 -1;39482 -1;35702 -1;37629 -1;39921 -1;40065 -1;33332 -1;40978 -1;41138 -1;41237 -1;41139 -1;41242 -1;41917 -1;41967 -1;36147 -1;42081 -1;42098 -1;42209 -1;42120 -1;42211 -1;42266 -1;42326 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10360 B12288.220;26098 B12288.225;28572 B12288.176;32619 B12288.200;32882 B12288.177;27943 B12288.223;29998 B12288.227;33383 B12288.201;34074 B12288.179;29724 B12288.212;37297 B12288.180;39157 B12288.202;39482 B12288.181;35702 B12288.213;37629 B12288.238;39921 B12288.203;40065 B12288.183;33332 B12288.218;40978 B12288.184;41138 B12288.239;41237 B12288.185;41139 B12288.224;41242 B12288.186;41917 B12288.234;41967 B12288.187;36147 B12288.214;42081 B12288.188;42098 B12288.206;42209 B12288.189;42120 B12288.215;42211 B12288.190;42266 B12288.207;42326 B12288.191"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10366 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-969077) 67108864, degreeTerms% "10366 1;10372 -1;18729 -1;20488 -1;20490 -1;21291 -1;27333 -1;29388 -1;29390 -1;31916 -1;28569 -1;29991 -1;32880 -1;34071 -1;37296 -1;37625 -1;39480 -1;40061 -1;28570 -1;32881 -1;29996 -1;34073 -1;37299 -1;39483 -1;37631 -1;40066 -1;40977 -1;41238 -1;41241 -1;41968 -1;42082 -1;42210 -1;42212 -1;42327 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10372 B12288.220;18729 B12288.160;20488 B12288.161;20490 B12288.162;21291 B12288.163;27333 B12288.164;29388 B12288.165;29390 B12288.166;31916 B12288.167;28569 B12288.168;29991 B12288.226;32880 B12288.170;34071 B12288.171;37296 B12288.172;37625 B12288.228;39480 B12288.174;40061 B12288.175;28570 B12288.176;32881 B12288.177;29996 B12288.227;34073 B12288.179;37299 B12288.180;39483 B12288.181;37631 B12288.238;40066 B12288.183;40977 B12288.184;41238 B12288.185;41241 B12288.186;41968 B12288.187;42082 B12288.188;42210 B12288.189;42212 B12288.190;42327 B12288.191"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10366 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2358099) 67108864, degreeTerms% "10366 1;10371 -1;19100 -1;20488 -1;21102 -1;21291 -1;27825 -1;29388 -1;31751 -1;31916 -1;27937 -1;29991 -1;33377 -1;34071 -1;35693 -1;37625 -1;39919 -1;40061 -1;32617 -1;32881 -1;33381 -1;34073 -1;39158 -1;39483 -1;39922 -1;40066 -1;41137 -1;41238 -1;41916 -1;41968 -1;42131 -1;42210 -1;42267 -1;42327 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10371 B12288.220;19100 B12288.192;20488 B12288.161;21102 B12288.193;21291 B12288.163;27825 B12288.194;29388 B12288.165;31751 B12288.195;31916 B12288.167;27937 B12288.196;29991 B12288.226;33377 B12288.197;34071 B12288.171;35693 B12288.198;37625 B12288.228;39919 B12288.199;40061 B12288.175;32617 B12288.200;32881 B12288.177;33381 B12288.201;34073 B12288.179;39158 B12288.202;39483 B12288.181;39922 B12288.203;40066 B12288.183;41137 B12288.233;41238 B12288.185;41916 B12288.234;41968 B12288.187;42131 B12288.235;42210 B12288.189;42267 B12288.207;42327 B12288.191"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10366 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1273569) 16777216, degreeTerms% "10366 1;10370 -1;19106 -1;20490 -1;21102 -1;21291 -1;27831 -1;29390 -1;31751 -1;31916 -1;32616 -1;32880 -1;33377 -1;34071 -1;39155 -1;39480 -1;39919 -1;40061 -1;27941 -1;29996 -1;33381 -1;34073 -1;35705 -1;37631 -1;39922 -1;40066 -1;41129 -1;41241 -1;41916 -1;41968 -1;42128 -1;42212 -1;42267 -1;42327 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10370 B12288.220;19106 B12288.222;20490 B12288.162;21102 B12288.193;21291 B12288.163;27831 B12288.209;29390 B12288.166;31751 B12288.195;31916 B12288.167;32616 B12288.217;32880 B12288.170;33377 B12288.197;34071 B12288.171;39155 B12288.211;39480 B12288.174;39919 B12288.199;40061 B12288.175;27941 B12288.223;29996 B12288.227;33381 B12288.201;34073 B12288.179;35705 B12288.213;37631 B12288.238;39922 B12288.203;40066 B12288.183;41129 B12288.230;41241 B12288.186;41916 B12288.234;41968 B12288.187;42128 B12288.215;42212 B12288.190;42267 B12288.207;42327 B12288.191"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10366 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3586739) 33554432, degreeTerms% "10366 1;10369 -1;25665 -1;27333 -1;27825 -1;29388 -1;27831 -1;29390 -1;31751 -1;31916 -1;29749 -1;37296 -1;35693 -1;37625 -1;39155 -1;39480 -1;39919 -1;40061 -1;29742 -1;37299 -1;39158 -1;39483 -1;35705 -1;37631 -1;39922 -1;40066 -1;36158 -1;42082 -1;42131 -1;42210 -1;42128 -1;42212 -1;42267 -1;42327 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10369 B12288.220;25665 B12288.208;27333 B12288.164;27825 B12288.194;29388 B12288.165;27831 B12288.209;29390 B12288.166;31751 B12288.195;31916 B12288.167;29749 B12288.210;37296 B12288.172;35693 B12288.198;37625 B12288.228;39155 B12288.211;39480 B12288.174;39919 B12288.199;40061 B12288.175;29742 B12288.212;37299 B12288.180;39158 B12288.202;39483 B12288.181;35705 B12288.213;37631 B12288.238;39922 B12288.203;40066 B12288.183;36158 B12288.231;42082 B12288.188;42131 B12288.235;42210 B12288.189;42128 B12288.215;42212 B12288.190;42267 B12288.207;42327 B12288.191"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10366 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (1828241) 67108864, degreeTerms% "10366 1;10368 -1;26092 -1;28569 -1;27937 -1;29991 -1;32616 -1;32880 -1;33377 -1;34071 -1;29749 -1;37296 -1;35693 -1;37625 -1;39155 -1;39480 -1;39919 -1;40061 -1;33314 -1;40977 -1;41137 -1;41238 -1;41129 -1;41241 -1;41916 -1;41968 -1;36158 -1;42082 -1;42131 -1;42210 -1;42128 -1;42212 -1;42267 -1;42327 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10368 B12288.220;26092 B12288.216;28569 B12288.168;27937 B12288.196;29991 B12288.226;32616 B12288.217;32880 B12288.170;33377 B12288.197;34071 B12288.171;29749 B12288.210;37296 B12288.172;35693 B12288.198;37625 B12288.228;39155 B12288.211;39480 B12288.174;39919 B12288.199;40061 B12288.175;33314 B12288.232;40977 B12288.184;41137 B12288.233;41238 B12288.185;41129 B12288.230;41241 B12288.186;41916 B12288.234;41968 B12288.187;36158 B12288.231;42082 B12288.188;42131 B12288.235;42210 B12288.189;42128 B12288.215;42212 B12288.190;42267 B12288.207;42327 B12288.191"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10366 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (2062665) 67108864, degreeTerms% "10366 1;10367 -1;26074 -1;28570 -1;32617 -1;32881 -1;27941 -1;29996 -1;33381 -1;34073 -1;29742 -1;37299 -1;39158 -1;39483 -1;35705 -1;37631 -1;39922 -1;40066 -1;33314 -1;40977 -1;41137 -1;41238 -1;41129 -1;41241 -1;41916 -1;41968 -1;36158 -1;42082 -1;42131 -1;42210 -1;42128 -1;42212 -1;42267 -1;42327 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10367 B12288.220;26074 B12288.225;28570 B12288.176;32617 B12288.200;32881 B12288.177;27941 B12288.223;29996 B12288.227;33381 B12288.201;34073 B12288.179;29742 B12288.212;37299 B12288.180;39158 B12288.202;39483 B12288.181;35705 B12288.213;37631 B12288.238;39922 B12288.203;40066 B12288.183;33314 B12288.232;40977 B12288.184;41137 B12288.233;41238 B12288.185;41129 B12288.230;41241 B12288.186;41916 B12288.234;41968 B12288.187;36158 B12288.231;42082 B12288.188;42131 B12288.235;42210 B12288.189;42128 B12288.215;42212 B12288.190;42267 B12288.207;42327 B12288.191"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10373 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2994309) 67108864, degreeTerms% "10373 1;10379 -1;18730 -1;20491 -1;20499 -1;21292 -1;27323 -1;29392 -1;29407 -1;31918 -1;28573 -1;29999 -1;32884 -1;34083 -1;37288 -1;37602 -1;39486 -1;40067 -1;28587 -1;32897 -1;30022 -1;34101 -1;37306 -1;39504 -1;37641 -1;40092 -1;40986 -1;41243 -1;41263 -1;41969 -1;42083 -1;42213 -1;42220 -1;42328 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10379 B12288.220;18730 B12288.160;20491 B12288.161;20499 B12288.162;21292 B12288.163;27323 B12288.164;29392 B12288.165;29407 B12288.166;31918 B12288.167;28573 B12288.168;29999 B12288.226;32884 B12288.170;34083 B12288.171;37288 B12288.172;37602 B12288.228;39486 B12288.174;40067 B12288.175;28587 B12288.176;32897 B12288.177;30022 B12288.178;34101 B12288.179;37306 B12288.180;39504 B12288.181;37641 B12288.238;40092 B12288.183;40986 B12288.184;41243 B12288.185;41263 B12288.186;41969 B12288.187;42083 B12288.188;42213 B12288.189;42220 B12288.190;42328 B12288.191"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10373 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-411691) 33554432, degreeTerms% "10373 1;10378 -1;19107 -1;20491 -1;21106 -1;21292 -1;27813 -1;29392 -1;31753 -1;31918 -1;27934 -1;29999 -1;33395 -1;34083 -1;35684 -1;37602 -1;39925 -1;40067 -1;32639 -1;32897 -1;33437 -1;34101 -1;39179 -1;39504 -1;39937 -1;40092 -1;41135 -1;41243 -1;41919 -1;41969 -1;42089 -1;42213 -1;42268 -1;42328 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10378 B12288.220;19107 B12288.192;20491 B12288.161;21106 B12288.193;21292 B12288.163;27813 B12288.194;29392 B12288.165;31753 B12288.195;31918 B12288.167;27934 B12288.229;29999 B12288.226;33395 B12288.197;34083 B12288.171;35684 B12288.198;37602 B12288.228;39925 B12288.199;40067 B12288.175;32639 B12288.200;32897 B12288.177;33437 B12288.201;34101 B12288.179;39179 B12288.202;39504 B12288.181;39937 B12288.203;40092 B12288.183;41135 B12288.239;41243 B12288.185;41919 B12288.221;41969 B12288.187;42089 B12288.206;42213 B12288.189;42268 B12288.207;42328 B12288.191"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10373 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (249695) 67108864, degreeTerms% "10373 1;10377 -1;19140 -1;20499 -1;21106 -1;21292 -1;27862 -1;29407 -1;31753 -1;31918 -1;32621 -1;32884 -1;33395 -1;34083 -1;39161 -1;39486 -1;39925 -1;40067 -1;27964 -1;30022 -1;33437 -1;34101 -1;35713 -1;37641 -1;39937 -1;40092 -1;41141 -1;41263 -1;41919 -1;41969 -1;42116 -1;42220 -1;42268 -1;42328 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10377 B12288.220;19140 B12288.222;20499 B12288.162;21106 B12288.193;21292 B12288.163;27862 B12288.209;29407 B12288.166;31753 B12288.195;31918 B12288.167;32621 B12288.217;32884 B12288.170;33395 B12288.197;34083 B12288.171;39161 B12288.211;39486 B12288.174;39925 B12288.199;40067 B12288.175;27964 B12288.223;30022 B12288.178;33437 B12288.201;34101 B12288.179;35713 B12288.213;37641 B12288.238;39937 B12288.203;40092 B12288.183;41141 B12288.243;41263 B12288.186;41919 B12288.221;41969 B12288.187;42116 B12288.215;42220 B12288.190;42268 B12288.207;42328 B12288.191"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10373 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-200077) 67108864, degreeTerms% "10373 1;10376 -1;25647 -1;27323 -1;27813 -1;29392 -1;27862 -1;29407 -1;31753 -1;31918 -1;29699 -1;37288 -1;35684 -1;37602 -1;39161 -1;39486 -1;39925 -1;40067 -1;29718 -1;37306 -1;39179 -1;39504 -1;35713 -1;37641 -1;39937 -1;40092 -1;36140 -1;42083 -1;42089 -1;42213 -1;42116 -1;42220 -1;42268 -1;42328 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10376 B12288.220;25647 B12288.208;27323 B12288.164;27813 B12288.194;29392 B12288.165;27862 B12288.209;29407 B12288.166;31753 B12288.195;31918 B12288.167;29699 B12288.210;37288 B12288.172;35684 B12288.198;37602 B12288.228;39161 B12288.211;39486 B12288.174;39925 B12288.199;40067 B12288.175;29718 B12288.212;37306 B12288.180;39179 B12288.202;39504 B12288.181;35713 B12288.213;37641 B12288.238;39937 B12288.203;40092 B12288.183;36140 B12288.214;42083 B12288.188;42089 B12288.206;42213 B12288.189;42116 B12288.215;42220 B12288.190;42268 B12288.207;42328 B12288.191"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10373 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1554781) 67108864, degreeTerms% "10373 1;10375 -1;26085 -1;28573 -1;27934 -1;29999 -1;32621 -1;32884 -1;33395 -1;34083 -1;29699 -1;37288 -1;35684 -1;37602 -1;39161 -1;39486 -1;39925 -1;40067 -1;33329 -1;40986 -1;41135 -1;41243 -1;41141 -1;41263 -1;41919 -1;41969 -1;36140 -1;42083 -1;42089 -1;42213 -1;42116 -1;42220 -1;42268 -1;42328 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10375 B12288.220;26085 B12288.216;28573 B12288.168;27934 B12288.229;29999 B12288.226;32621 B12288.217;32884 B12288.170;33395 B12288.197;34083 B12288.171;29699 B12288.210;37288 B12288.172;35684 B12288.198;37602 B12288.228;39161 B12288.211;39486 B12288.174;39925 B12288.199;40067 B12288.175;33329 B12288.218;40986 B12288.184;41135 B12288.239;41243 B12288.185;41141 B12288.243;41263 B12288.186;41919 B12288.221;41969 B12288.187;36140 B12288.214;42083 B12288.188;42089 B12288.206;42213 B12288.189;42116 B12288.215;42220 B12288.190;42268 B12288.207;42328 B12288.191"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10373 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1886801) 67108864, degreeTerms% "10373 1;10374 -1;26103 -1;28587 -1;32639 -1;32897 -1;27964 -1;30022 -1;33437 -1;34101 -1;29718 -1;37306 -1;39179 -1;39504 -1;35713 -1;37641 -1;39937 -1;40092 -1;33329 -1;40986 -1;41135 -1;41243 -1;41141 -1;41263 -1;41919 -1;41969 -1;36140 -1;42083 -1;42089 -1;42213 -1;42116 -1;42220 -1;42268 -1;42328 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10374 B12288.220;26103 B12288.225;28587 B12288.176;32639 B12288.200;32897 B12288.177;27964 B12288.223;30022 B12288.178;33437 B12288.201;34101 B12288.179;29718 B12288.212;37306 B12288.180;39179 B12288.202;39504 B12288.181;35713 B12288.213;37641 B12288.238;39937 B12288.203;40092 B12288.183;33329 B12288.218;40986 B12288.184;41135 B12288.239;41243 B12288.185;41141 B12288.243;41263 B12288.186;41919 B12288.221;41969 B12288.187;36140 B12288.214;42083 B12288.188;42089 B12288.206;42213 B12288.189;42116 B12288.215;42220 B12288.190;42268 B12288.207;42328 B12288.191"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10380 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (315927) 16777216, degreeTerms% "10380 1;10386 -1;18731 -1;20492 -1;20500 -1;21294 -1;27327 -1;29394 -1;29408 -1;31920 -1;28574 -1;30001 -1;32885 -1;34084 -1;37290 -1;37605 -1;39487 -1;40068 -1;28584 -1;32895 -1;30021 -1;34099 -1;37308 -1;39505 -1;37643 -1;40093 -1;40981 -1;41244 -1;41262 -1;41970 -1;42084 -1;42214 -1;42221 -1;42329 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10386 B12288.220;18731 B12288.160;20492 B12288.161;20500 B12288.162;21294 B12288.163;27327 B12288.164;29394 B12288.165;29408 B12288.166;31920 B12288.167;28574 B12288.168;30001 B12288.226;32885 B12288.170;34084 B12288.171;37290 B12288.172;37605 B12288.228;39487 B12288.174;40068 B12288.175;28584 B12288.176;32895 B12288.177;30021 B12288.178;34099 B12288.179;37308 B12288.180;39505 B12288.181;37643 B12288.238;40093 B12288.183;40981 B12288.184;41244 B12288.185;41262 B12288.186;41970 B12288.187;42084 B12288.188;42214 B12288.189;42221 B12288.190;42329 B12288.191"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10380 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1725473) 67108864, degreeTerms% "10380 1;10385 -1;19108 -1;20492 -1;21107 -1;21294 -1;27816 -1;29394 -1;31755 -1;31920 -1;27936 -1;30001 -1;33396 -1;34084 -1;35685 -1;37605 -1;39926 -1;40068 -1;32634 -1;32895 -1;33432 -1;34099 -1;39180 -1;39505 -1;39938 -1;40093 -1;41136 -1;41244 -1;41920 -1;41970 -1;42096 -1;42214 -1;42269 -1;42329 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10385 B12288.220;19108 B12288.192;20492 B12288.161;21107 B12288.193;21294 B12288.163;27816 B12288.194;29394 B12288.165;31755 B12288.195;31920 B12288.167;27936 B12288.229;30001 B12288.226;33396 B12288.197;34084 B12288.171;35685 B12288.198;37605 B12288.228;39926 B12288.199;40068 B12288.175;32634 B12288.200;32895 B12288.177;33432 B12288.201;34099 B12288.179;39180 B12288.202;39505 B12288.181;39938 B12288.203;40093 B12288.183;41136 B12288.233;41244 B12288.185;41920 B12288.234;41970 B12288.187;42096 B12288.206;42214 B12288.189;42269 B12288.207;42329 B12288.191"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10380 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (2821195) 67108864, degreeTerms% "10380 1;10384 -1;19141 -1;20500 -1;21107 -1;21294 -1;27864 -1;29408 -1;31755 -1;31920 -1;32622 -1;32885 -1;33396 -1;34084 -1;39162 -1;39487 -1;39926 -1;40068 -1;27960 -1;30021 -1;33432 -1;34099 -1;35716 -1;37643 -1;39938 -1;40093 -1;41134 -1;41262 -1;41920 -1;41970 -1;42118 -1;42221 -1;42269 -1;42329 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10384 B12288.220;19141 B12288.222;20500 B12288.162;21107 B12288.193;21294 B12288.163;27864 B12288.209;29408 B12288.166;31755 B12288.195;31920 B12288.167;32622 B12288.217;32885 B12288.170;33396 B12288.197;34084 B12288.171;39162 B12288.211;39487 B12288.174;39926 B12288.199;40068 B12288.175;27960 B12288.240;30021 B12288.178;33432 B12288.201;34099 B12288.179;35716 B12288.213;37643 B12288.238;39938 B12288.203;40093 B12288.183;41134 B12288.230;41262 B12288.186;41920 B12288.234;41970 B12288.187;42118 B12288.215;42221 B12288.190;42269 B12288.207;42329 B12288.191"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12448
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12464

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10380 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2459825) 33554432, degreeTerms% "10380 1;10383 -1;25653 -1;27327 -1;27816 -1;29394 -1;27864 -1;29408 -1;31755 -1;31920 -1;29706 -1;37290 -1;35685 -1;37605 -1;39162 -1;39487 -1;39926 -1;40068 -1;29721 -1;37308 -1;39180 -1;39505 -1;35716 -1;37643 -1;39938 -1;40093 -1;36145 -1;42084 -1;42096 -1;42214 -1;42118 -1;42221 -1;42269 -1;42329 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10383 B12288.220;25653 B12288.208;27327 B12288.164;27816 B12288.194;29394 B12288.165;27864 B12288.209;29408 B12288.166;31755 B12288.195;31920 B12288.167;29706 B12288.210;37290 B12288.172;35685 B12288.198;37605 B12288.228;39162 B12288.211;39487 B12288.174;39926 B12288.199;40068 B12288.175;29721 B12288.212;37308 B12288.180;39180 B12288.202;39505 B12288.181;35716 B12288.213;37643 B12288.238;39938 B12288.203;40093 B12288.183;36145 B12288.214;42084 B12288.188;42096 B12288.206;42214 B12288.189;42118 B12288.215;42221 B12288.190;42269 B12288.207;42329 B12288.191"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10380 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1158677) 67108864, degreeTerms% "10380 1;10382 -1;26086 -1;28574 -1;27936 -1;30001 -1;32622 -1;32885 -1;33396 -1;34084 -1;29706 -1;37290 -1;35685 -1;37605 -1;39162 -1;39487 -1;39926 -1;40068 -1;33312 -1;40981 -1;41136 -1;41244 -1;41134 -1;41262 -1;41920 -1;41970 -1;36145 -1;42084 -1;42096 -1;42214 -1;42118 -1;42221 -1;42269 -1;42329 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10382 B12288.220;26086 B12288.216;28574 B12288.168;27936 B12288.229;30001 B12288.226;32622 B12288.217;32885 B12288.170;33396 B12288.197;34084 B12288.171;29706 B12288.210;37290 B12288.172;35685 B12288.198;37605 B12288.228;39162 B12288.211;39487 B12288.174;39926 B12288.199;40068 B12288.175;33312 B12288.232;40981 B12288.184;41136 B12288.233;41244 B12288.185;41134 B12288.230;41262 B12288.186;41920 B12288.234;41970 B12288.187;36145 B12288.214;42084 B12288.188;42096 B12288.206;42214 B12288.189;42118 B12288.215;42221 B12288.190;42269 B12288.207;42329 B12288.191"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10380 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (572187) 16777216, degreeTerms% "10380 1;10381 -1;26076 -1;28584 -1;32634 -1;32895 -1;27960 -1;30021 -1;33432 -1;34099 -1;29721 -1;37308 -1;39180 -1;39505 -1;35716 -1;37643 -1;39938 -1;40093 -1;33312 -1;40981 -1;41136 -1;41244 -1;41134 -1;41262 -1;41920 -1;41970 -1;36145 -1;42084 -1;42096 -1;42214 -1;42118 -1;42221 -1;42269 -1;42329 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10381 B12288.220;26076 B12288.225;28584 B12288.176;32634 B12288.200;32895 B12288.177;27960 B12288.240;30021 B12288.178;33432 B12288.201;34099 B12288.179;29721 B12288.212;37308 B12288.180;39180 B12288.202;39505 B12288.181;35716 B12288.213;37643 B12288.238;39938 B12288.203;40093 B12288.183;33312 B12288.232;40981 B12288.184;41136 B12288.233;41244 B12288.185;41134 B12288.230;41262 B12288.186;41920 B12288.234;41970 B12288.187;36145 B12288.214;42084 B12288.188;42096 B12288.206;42214 B12288.189;42118 B12288.215;42221 B12288.190;42269 B12288.207;42329 B12288.191"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10387 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (168963) 67108864, degreeTerms% "10387 1;10391 -1;18732 -1;20493 -2;21295 -1;27324 -1;29395 -2;31921 -1;28577 -2;30007 -2;32887 -2;34087 -2;37291 -2;37611 -2;39489 -2;40072 -2;40987 -1;41248 -2;41971 -1;42085 -1;42215 -2;42330 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10391 B12288.159;18732 B12288.160;20493 B12288.161;20493 B12288.162;21295 B12288.163;27324 B12288.164;29395 B12288.165;29395 B12288.166;31921 B12288.167;28577 B12288.168;30007 B12288.226;32887 B12288.170;34087 B12288.171;37291 B12288.172;37611 B12288.228;39489 B12288.174;40072 B12288.175;28577 B12288.176;32887 B12288.177;30007 B12288.227;34087 B12288.179;37291 B12288.180;39489 B12288.181;37611 B12288.238;40072 B12288.183;40987 B12288.184;41248 B12288.185;41248 B12288.186;41971 B12288.187;42085 B12288.188;42215 B12288.189;42215 B12288.190;42330 B12288.191"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10387 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-141449) 33554432, degreeTerms% "10387 1;10390 -1;19113 -1;20493 -1;21109 -1;21295 -1;27820 -1;29395 -1;31756 -1;31921 -1;27943 -1;30007 -1;33402 -2;34087 -2;35688 -1;37611 -1;39928 -2;40072 -2;32625 -1;32887 -1;39164 -1;39489 -1;41139 -1;41248 -1;41923 -1;41971 -1;42092 -1;42215 -1;42270 -1;42330 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10390 B12288.159;19113 B12288.192;20493 B12288.161;21109 B12288.193;21295 B12288.163;27820 B12288.194;29395 B12288.165;31756 B12288.195;31921 B12288.167;27943 B12288.229;30007 B12288.226;33402 B12288.197;34087 B12288.171;35688 B12288.198;37611 B12288.228;39928 B12288.199;40072 B12288.175;32625 B12288.200;32887 B12288.177;33402 B12288.201;34087 B12288.179;39164 B12288.202;39489 B12288.181;39928 B12288.203;40072 B12288.183;41139 B12288.239;41248 B12288.185;41923 B12288.221;41971 B12288.187;42092 B12288.206;42215 B12288.189;42270 B12288.207;42330 B12288.191"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10387 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-141449) 33554432, degreeTerms% "10387 1;10390 -1;19113 -1;20493 -1;21109 -1;21295 -1;27820 -1;29395 -1;31756 -1;31921 -1;32625 -1;32887 -1;33402 -2;34087 -2;39164 -1;39489 -1;39928 -2;40072 -2;27943 -1;30007 -1;35688 -1;37611 -1;41139 -1;41248 -1;41923 -1;41971 -1;42092 -1;42215 -1;42270 -1;42330 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10390 B12288.159;19113 B12288.192;20493 B12288.161;21109 B12288.193;21295 B12288.163;27820 B12288.194;29395 B12288.165;31756 B12288.195;31921 B12288.167;27943 B12288.229;30007 B12288.226;33402 B12288.197;34087 B12288.171;35688 B12288.198;37611 B12288.228;39928 B12288.199;40072 B12288.175;32625 B12288.200;32887 B12288.177;33402 B12288.201;34087 B12288.179;39164 B12288.202;39489 B12288.181;39928 B12288.203;40072 B12288.183;41139 B12288.239;41248 B12288.185;41923 B12288.221;41971 B12288.187;42092 B12288.206;42215 B12288.189;42270 B12288.207;42330 B12288.191"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10387 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-4599819) 67108864, degreeTerms% "10387 1;10389 -1;25648 -1;27324 -1;27820 -2;29395 -2;31756 -1;31921 -1;29701 -2;37291 -2;35688 -2;37611 -2;39164 -2;39489 -2;39928 -2;40072 -2;36141 -1;42085 -1;42092 -2;42215 -2;42270 -1;42330 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10389 B12288.159;25648 B12288.208;27324 B12288.164;27820 B12288.194;29395 B12288.165;27820 B12288.209;29395 B12288.166;31756 B12288.195;31921 B12288.167;29701 B12288.210;37291 B12288.172;35688 B12288.198;37611 B12288.228;39164 B12288.211;39489 B12288.174;39928 B12288.199;40072 B12288.175;29701 B12288.212;37291 B12288.180;39164 B12288.202;39489 B12288.181;35688 B12288.213;37611 B12288.238;39928 B12288.203;40072 B12288.183;36141 B12288.214;42085 B12288.188;42092 B12288.206;42215 B12288.189;42092 B12288.215;42215 B12288.190;42270 B12288.207;42330 B12288.191"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10387 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-4421137) 67108864, degreeTerms% "10387 1;10388 -1;26089 -1;28577 -1;27943 -1;30007 -1;32625 -1;32887 -1;33402 -1;34087 -1;29701 -1;37291 -1;35688 -1;37611 -1;39164 -1;39489 -1;39928 -1;40072 -1;33330 -1;40987 -1;41139 -2;41248 -2;41923 -1;41971 -1;36141 -1;42085 -1;42092 -2;42215 -2;42270 -1;42330 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10388 B12288.159;26089 B12288.216;28577 B12288.168;27943 B12288.229;30007 B12288.226;32625 B12288.217;32887 B12288.170;33402 B12288.197;34087 B12288.171;29701 B12288.210;37291 B12288.172;35688 B12288.198;37611 B12288.228;39164 B12288.211;39489 B12288.174;39928 B12288.199;40072 B12288.175;33330 B12288.218;40987 B12288.184;41139 B12288.239;41248 B12288.185;41139 B12288.243;41248 B12288.186;41923 B12288.221;41971 B12288.187;36141 B12288.214;42085 B12288.188;42092 B12288.206;42215 B12288.189;42092 B12288.215;42215 B12288.190;42270 B12288.207;42330 B12288.191"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10387 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-4421137) 67108864, degreeTerms% "10387 1;10388 -1;26089 -1;28577 -1;32625 -1;32887 -1;27943 -1;30007 -1;33402 -1;34087 -1;29701 -1;37291 -1;39164 -1;39489 -1;35688 -1;37611 -1;39928 -1;40072 -1;33330 -1;40987 -1;41139 -2;41248 -2;41923 -1;41971 -1;36141 -1;42085 -1;42092 -2;42215 -2;42270 -1;42330 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10388 B12288.159;26089 B12288.216;28577 B12288.168;27943 B12288.229;30007 B12288.226;32625 B12288.217;32887 B12288.170;33402 B12288.197;34087 B12288.171;29701 B12288.210;37291 B12288.172;35688 B12288.198;37611 B12288.228;39164 B12288.211;39489 B12288.174;39928 B12288.199;40072 B12288.175;33330 B12288.218;40987 B12288.184;41139 B12288.239;41248 B12288.185;41139 B12288.243;41248 B12288.186;41923 B12288.221;41971 B12288.187;36141 B12288.214;42085 B12288.188;42092 B12288.206;42215 B12288.189;42092 B12288.215;42215 B12288.190;42270 B12288.207;42330 B12288.191"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10392 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (429119) 8388608, degreeTerms% "10392 1;10398 -1;18733 -1;20494 -1;20497 -1;21297 -1;27328 -1;29396 -1;29404 -1;31923 -1;28575 -1;30005 -1;32886 -1;34086 -1;37293 -1;37613 -1;39490 -1;40073 -1;28581 -1;32891 -1;30019 -1;34092 -1;37302 -1;39495 -1;37635 -1;40078 -1;40983 -1;41247 -1;41253 -1;41972 -1;42086 -1;42216 -1;42218 -1;42331 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10398 B12288.220;18733 B12288.160;20494 B12288.161;20497 B12288.162;21297 B12288.163;27328 B12288.164;29396 B12288.165;29404 B12288.166;31923 B12288.167;28575 B12288.168;30005 B12288.226;32886 B12288.170;34086 B12288.171;37293 B12288.172;37613 B12288.228;39490 B12288.174;40073 B12288.175;28581 B12288.176;32891 B12288.177;30019 B12288.227;34092 B12288.179;37302 B12288.180;39495 B12288.181;37635 B12288.238;40078 B12288.183;40983 B12288.244;41247 B12288.185;41253 B12288.186;41972 B12288.187;42086 B12288.188;42216 B12288.189;42218 B12288.190;42331 B12288.191"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10392 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-104041) 8388608, degreeTerms% "10392 1;10397 -1;19114 -1;20494 -1;21110 -1;21297 -1;27822 -1;29396 -1;31758 -1;31923 -1;27939 -1;30005 -1;33400 -1;34086 -1;35690 -1;37613 -1;39929 -1;40073 -1;32630 -1;32891 -1;33410 -1;34092 -1;39170 -1;39495 -1;39932 -1;40078 -1;41128 -1;41247 -1;41922 -1;41972 -1;42095 -1;42216 -1;42271 -1;42331 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10397 B12288.220;19114 B12288.192;20494 B12288.161;21110 B12288.193;21297 B12288.163;27822 B12288.194;29396 B12288.165;31758 B12288.195;31923 B12288.167;27939 B12288.229;30005 B12288.226;33400 B12288.197;34086 B12288.171;35690 B12288.198;37613 B12288.228;39929 B12288.199;40073 B12288.175;32630 B12288.200;32891 B12288.177;33410 B12288.201;34092 B12288.179;39170 B12288.202;39495 B12288.181;39932 B12288.203;40078 B12288.183;41128 B12288.233;41247 B12288.185;41922 B12288.245;41972 B12288.187;42095 B12288.206;42216 B12288.189;42271 B12288.207;42331 B12288.191"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10392 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-11287451) 67108864, degreeTerms% "10392 1;10396 -1;19120 -1;20497 -1;21110 -1;21297 -1;27844 -1;29404 -1;31758 -1;31923 -1;32623 -1;32886 -1;33400 -1;34086 -1;39165 -1;39490 -1;39929 -1;40073 -1;27951 -1;30019 -1;33410 -1;34092 -1;35695 -1;37635 -1;39932 -1;40078 -1;41140 -1;41253 -1;41922 -1;41972 -1;42119 -1;42218 -1;42271 -1;42331 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10396 B12288.220;19120 B12288.222;20497 B12288.162;21110 B12288.193;21297 B12288.163;27844 B12288.209;29404 B12288.166;31758 B12288.195;31923 B12288.167;32623 B12288.217;32886 B12288.170;33400 B12288.197;34086 B12288.171;39165 B12288.211;39490 B12288.174;39929 B12288.199;40073 B12288.175;27951 B12288.240;30019 B12288.227;33410 B12288.201;34092 B12288.179;35695 B12288.213;37635 B12288.238;39932 B12288.203;40078 B12288.183;41140 B12288.230;41253 B12288.186;41922 B12288.245;41972 B12288.187;42119 B12288.215;42218 B12288.190;42271 B12288.207;42331 B12288.191"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10392 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-9740843) 67108864, degreeTerms% "10392 1;10395 -1;25654 -1;27328 -1;27822 -1;29396 -1;27844 -1;29404 -1;31758 -1;31923 -1;29704 -1;37293 -1;35690 -1;37613 -1;39165 -1;39490 -1;39929 -1;40073 -1;29723 -1;37302 -1;39170 -1;39495 -1;35695 -1;37635 -1;39932 -1;40078 -1;36143 -1;42086 -1;42095 -1;42216 -1;42119 -1;42218 -1;42271 -1;42331 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10395 B12288.220;25654 B12288.208;27328 B12288.164;27822 B12288.194;29396 B12288.165;27844 B12288.209;29404 B12288.166;31758 B12288.195;31923 B12288.167;29704 B12288.210;37293 B12288.172;35690 B12288.198;37613 B12288.228;39165 B12288.211;39490 B12288.174;39929 B12288.199;40073 B12288.175;29723 B12288.212;37302 B12288.180;39170 B12288.202;39495 B12288.181;35695 B12288.213;37635 B12288.238;39932 B12288.203;40078 B12288.183;36143 B12288.214;42086 B12288.188;42095 B12288.206;42216 B12288.189;42119 B12288.215;42218 B12288.190;42271 B12288.207;42331 B12288.191"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10392 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-5040137) 67108864, degreeTerms% "10392 1;10394 -1;26072 -1;28575 -1;27939 -1;30005 -1;32623 -1;32886 -1;33400 -1;34086 -1;29704 -1;37293 -1;35690 -1;37613 -1;39165 -1;39490 -1;39929 -1;40073 -1;33311 -1;40983 -1;41128 -1;41247 -1;41140 -1;41253 -1;41922 -1;41972 -1;36143 -1;42086 -1;42095 -1;42216 -1;42119 -1;42218 -1;42271 -1;42331 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10394 B12288.220;26072 B12288.216;28575 B12288.168;27939 B12288.229;30005 B12288.226;32623 B12288.217;32886 B12288.170;33400 B12288.197;34086 B12288.171;29704 B12288.210;37293 B12288.172;35690 B12288.198;37613 B12288.228;39165 B12288.211;39490 B12288.174;39929 B12288.199;40073 B12288.175;33311 B12288.218;40983 B12288.244;41128 B12288.233;41247 B12288.185;41140 B12288.230;41253 B12288.186;41922 B12288.245;41972 B12288.187;36143 B12288.214;42086 B12288.188;42095 B12288.206;42216 B12288.189;42119 B12288.215;42218 B12288.190;42271 B12288.207;42331 B12288.191"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10392 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (1576321) 33554432, degreeTerms% "10392 1;10393 -1;26094 -1;28581 -1;32630 -1;32891 -1;27951 -1;30019 -1;33410 -1;34092 -1;29723 -1;37302 -1;39170 -1;39495 -1;35695 -1;37635 -1;39932 -1;40078 -1;33311 -1;40983 -1;41128 -1;41247 -1;41140 -1;41253 -1;41922 -1;41972 -1;36143 -1;42086 -1;42095 -1;42216 -1;42119 -1;42218 -1;42271 -1;42331 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10393 B12288.220;26094 B12288.225;28581 B12288.176;32630 B12288.200;32891 B12288.177;27951 B12288.240;30019 B12288.227;33410 B12288.201;34092 B12288.179;29723 B12288.212;37302 B12288.180;39170 B12288.202;39495 B12288.181;35695 B12288.213;37635 B12288.238;39932 B12288.203;40078 B12288.183;33311 B12288.218;40983 B12288.244;41128 B12288.233;41247 B12288.185;41140 B12288.230;41253 B12288.186;41922 B12288.245;41972 B12288.187;36143 B12288.214;42086 B12288.188;42095 B12288.206;42216 B12288.189;42119 B12288.215;42218 B12288.190;42271 B12288.207;42331 B12288.191"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10399 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-104833) 4194304, degreeTerms% "10399 1;10405 -1;18734 -1;20495 -1;20501 -1;21298 -1;27334 -1;29403 -1;29410 -1;31925 -1;28578 -1;30015 -1;32889 -1;34089 -1;37301 -1;37632 -1;39493 -1;40074 -1;28582 -1;32893 -1;30020 -1;34098 -1;37313 -1;39508 -1;37644 -1;40094 -1;40980 -1;41249 -1;41261 -1;41973 -1;42087 -1;42217 -1;42222 -1;42332 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10405 B12288.220;18734 B12288.160;20495 B12288.161;20501 B12288.162;21298 B12288.163;27334 B12288.164;29403 B12288.165;29410 B12288.166;31925 B12288.167;28578 B12288.168;30015 B12288.226;32889 B12288.170;34089 B12288.171;37301 B12288.172;37632 B12288.228;39493 B12288.174;40074 B12288.175;28582 B12288.176;32893 B12288.177;30020 B12288.178;34098 B12288.179;37313 B12288.180;39508 B12288.181;37644 B12288.182;40094 B12288.183;40980 B12288.184;41249 B12288.185;41261 B12288.186;41973 B12288.187;42087 B12288.188;42217 B12288.189;42222 B12288.190;42332 B12288.191"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12464
end
