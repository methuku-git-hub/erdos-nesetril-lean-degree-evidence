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
namespace EN.Certificate.ReplayDegreeRows.Rows13376

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11381 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-468233) 67108864, degreeTerms% "11381 1;11384 -1;26654 -1;28038 -1;29323 -1;30167 -1;33256 -1;33772 -1;34170 -1;34550 -1;33833 -1;35831 -1;37585 -1;37771 -1;40435 -1;40528 -1;40680 -1;40798 -1;39269 -1;41466 -1;41615 -1;41776 -1;42164 -1;42301 -1;42533 -1;42717 -1;42337 -1;42878 -1;42982 -1;43043 -1;43157 -1;43233 -1;43298 -1;43351 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11384 B13248.66;26654 B13248.124;28038 B13248.143;29323 B13248.101;30167 B13248.72;33256 B13248.116;33772 B13248.73;34170 B13248.102;34550 B13248.74;33833 B13248.125;35831 B13248.79;37585 B13248.105;37771 B13248.80;40435 B13248.118;40528 B13248.81;40680 B13248.106;40798 B13248.82;39269 B13248.126;41466 B13248.144;41615 B13248.109;41776 B13248.88;42164 B13248.120;42301 B13248.89;42533 B13248.110;42717 B13248.90;42337 B13248.127;42878 B13248.133;42982 B13248.113;43043 B13248.96;43157 B13248.122;43233 B13248.97;43298 B13248.114;43351 B13248.98"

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

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11381 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1986185) 67108864, degreeTerms% "11381 1;11383 -1;26702 -1;28052 -1;29336 -1;30190 -1;33267 -1;33793 -1;34178 -1;34560 -1;33833 -1;35831 -1;37585 -1;37771 -1;40435 -1;40528 -1;40680 -1;40798 -1;39334 -1;41477 -1;41624 -1;41787 -1;42184 -1;42312 -1;42543 -1;42729 -1;42337 -1;42878 -1;42982 -1;43043 -1;43157 -1;43233 -1;43298 -1;43351 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11383 B13248.66;26702 B13248.134;28052 B13248.145;29336 B13248.103;30190 B13248.76;33267 B13248.117;33793 B13248.77;34178 B13248.104;34560 B13248.78;33833 B13248.125;35831 B13248.79;37585 B13248.105;37771 B13248.80;40435 B13248.118;40528 B13248.81;40680 B13248.106;40798 B13248.82;39334 B13248.129;41477 B13248.147;41624 B13248.111;41787 B13248.92;42184 B13248.121;42312 B13248.132;42543 B13248.112;42729 B13248.94;42337 B13248.127;42878 B13248.133;42982 B13248.113;43043 B13248.96;43157 B13248.122;43233 B13248.97;43298 B13248.114;43351 B13248.98"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11381 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-328739) 67108864, degreeTerms% "11381 1;11382 -1;34889 -1;35122 -1;35336 -1;35563 -1;35930 -1;36237 -1;36333 -1;36560 -1;39269 -1;41466 -1;41615 -1;41776 -1;42164 -1;42301 -1;42533 -1;42717 -1;39334 -1;41477 -1;41624 -1;41787 -1;42184 -1;42312 -1;42543 -1;42729 -1;42337 -1;42878 -1;42982 -1;43043 -1;43157 -1;43233 -1;43298 -1;43351 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11382 B13248.66;34889 B13248.128;35122 B13248.83;35336 B13248.107;35563 B13248.84;35930 B13248.119;36237 B13248.142;36333 B13248.108;36560 B13248.86;39269 B13248.126;41466 B13248.144;41615 B13248.109;41776 B13248.88;42164 B13248.120;42301 B13248.89;42533 B13248.110;42717 B13248.90;39334 B13248.129;41477 B13248.147;41624 B13248.111;41787 B13248.92;42184 B13248.121;42312 B13248.132;42543 B13248.112;42729 B13248.94;42337 B13248.127;42878 B13248.133;42982 B13248.113;43043 B13248.96;43157 B13248.122;43233 B13248.97;43298 B13248.114;43351 B13248.98"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11388 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (254225) 67108864, degreeTerms% "11388 1;11394 -1;19316 -1;20740 -1;21242 -1;21463 -1;28042 -1;30169 -1;33774 -1;34552 -1;28048 -1;30188 -1;33791 -1;34559 -1;35833 -1;37773 -1;40529 -1;40799 -1;35123 -1;35564 -1;36238 -1;36561 -1;41468 -1;41777 -1;42302 -1;42718 -1;41475 -1;41786 -1;42311 -1;42728 -1;42880 -1;43044 -1;43234 -1;43352 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11394 B13248.66;19316 B13248.67;20740 B13248.68;21242 B13248.141;21463 B13248.70;28042 B13248.143;30169 B13248.72;33774 B13248.73;34552 B13248.74;28048 B13248.145;30188 B13248.76;33791 B13248.77;34559 B13248.78;35833 B13248.79;37773 B13248.80;40529 B13248.81;40799 B13248.82;35123 B13248.83;35564 B13248.84;36238 B13248.142;36561 B13248.86;41468 B13248.146;41777 B13248.88;42302 B13248.89;42718 B13248.90;41475 B13248.147;41786 B13248.92;42311 B13248.132;42728 B13248.94;42880 B13248.133;43044 B13248.96;43234 B13248.97;43352 B13248.98"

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
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11388 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (35395) 67108864, degreeTerms% "11388 1;11393 -1;19797 -1;20740 -1;21342 -1;21463 -1;29325 -1;30169 -1;34172 -1;34552 -1;29334 -1;30188 -1;34176 -1;34559 -1;37587 -1;37773 -1;40681 -1;40799 -1;35337 -1;35564 -1;36334 -1;36561 -1;41616 -1;41777 -1;42534 -1;42718 -1;41623 -1;41786 -1;42542 -1;42728 -1;42983 -1;43044 -1;43299 -1;43352 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11393 B13248.66;19797 B13248.99;20740 B13248.68;21342 B13248.100;21463 B13248.70;29325 B13248.101;30169 B13248.72;34172 B13248.102;34552 B13248.74;29334 B13248.103;30188 B13248.76;34176 B13248.104;34559 B13248.78;37587 B13248.105;37773 B13248.80;40681 B13248.106;40799 B13248.82;35337 B13248.107;35564 B13248.84;36334 B13248.108;36561 B13248.86;41616 B13248.109;41777 B13248.88;42534 B13248.110;42718 B13248.90;41623 B13248.111;41786 B13248.92;42542 B13248.112;42728 B13248.94;42983 B13248.113;43044 B13248.96;43299 B13248.114;43352 B13248.98"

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
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11388 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (223187) 67108864, degreeTerms% "11388 1;11392 -1;20966 -1;21242 -1;21342 -1;21463 -1;33258 -1;33774 -1;34172 -1;34552 -1;33265 -1;33791 -1;34176 -1;34559 -1;40436 -1;40529 -1;40681 -1;40799 -1;35931 -1;36238 -1;36334 -1;36561 -1;42165 -1;42302 -1;42534 -1;42718 -1;42183 -1;42311 -1;42542 -1;42728 -1;43158 -1;43234 -1;43299 -1;43352 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11392 B13248.66;20966 B13248.153;21242 B13248.141;21342 B13248.100;21463 B13248.70;33258 B13248.116;33774 B13248.73;34172 B13248.102;34552 B13248.74;33265 B13248.117;33791 B13248.77;34176 B13248.104;34559 B13248.78;40436 B13248.118;40529 B13248.81;40681 B13248.106;40799 B13248.82;35931 B13248.154;36238 B13248.142;36334 B13248.108;36561 B13248.86;42165 B13248.120;42302 B13248.89;42534 B13248.110;42718 B13248.90;42183 B13248.121;42311 B13248.132;42542 B13248.112;42728 B13248.94;43158 B13248.122;43234 B13248.97;43299 B13248.114;43352 B13248.98"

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
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11388 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-95307) 8388608, degreeTerms% "11388 1;11391 -1;26662 -1;28042 -1;29325 -1;30169 -1;33258 -1;33774 -1;34172 -1;34552 -1;33837 -1;35833 -1;37587 -1;37773 -1;40436 -1;40529 -1;40681 -1;40799 -1;39278 -1;41468 -1;41616 -1;41777 -1;42165 -1;42302 -1;42534 -1;42718 -1;42341 -1;42880 -1;42983 -1;43044 -1;43158 -1;43234 -1;43299 -1;43352 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11391 B13248.66;26662 B13248.124;28042 B13248.143;29325 B13248.101;30169 B13248.72;33258 B13248.116;33774 B13248.73;34172 B13248.102;34552 B13248.74;33837 B13248.125;35833 B13248.79;37587 B13248.105;37773 B13248.80;40436 B13248.118;40529 B13248.81;40681 B13248.106;40799 B13248.82;39278 B13248.126;41468 B13248.146;41616 B13248.109;41777 B13248.88;42165 B13248.120;42302 B13248.89;42534 B13248.110;42718 B13248.90;42341 B13248.127;42880 B13248.133;42983 B13248.113;43044 B13248.96;43158 B13248.122;43234 B13248.97;43299 B13248.114;43352 B13248.98"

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
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11388 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-799083) 67108864, degreeTerms% "11388 1;11390 -1;26676 -1;28048 -1;29334 -1;30188 -1;33265 -1;33791 -1;34176 -1;34559 -1;33837 -1;35833 -1;37587 -1;37773 -1;40436 -1;40529 -1;40681 -1;40799 -1;39295 -1;41475 -1;41623 -1;41786 -1;42183 -1;42311 -1;42542 -1;42728 -1;42341 -1;42880 -1;42983 -1;43044 -1;43158 -1;43234 -1;43299 -1;43352 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11390 B13248.66;26676 B13248.134;28048 B13248.145;29334 B13248.103;30188 B13248.76;33265 B13248.117;33791 B13248.77;34176 B13248.104;34559 B13248.78;33837 B13248.125;35833 B13248.79;37587 B13248.105;37773 B13248.80;40436 B13248.118;40529 B13248.81;40681 B13248.106;40799 B13248.82;39295 B13248.129;41475 B13248.147;41623 B13248.111;41786 B13248.92;42183 B13248.121;42311 B13248.132;42542 B13248.112;42728 B13248.94;42341 B13248.127;42880 B13248.133;42983 B13248.113;43044 B13248.96;43158 B13248.122;43234 B13248.97;43299 B13248.114;43352 B13248.98"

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
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11388 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (405929) 33554432, degreeTerms% "11388 1;11389 -1;34890 -1;35123 -1;35337 -1;35564 -1;35931 -1;36238 -1;36334 -1;36561 -1;39278 -1;41468 -1;41616 -1;41777 -1;42165 -1;42302 -1;42534 -1;42718 -1;39295 -1;41475 -1;41623 -1;41786 -1;42183 -1;42311 -1;42542 -1;42728 -1;42341 -1;42880 -1;42983 -1;43044 -1;43158 -1;43234 -1;43299 -1;43352 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11389 B13248.66;34890 B13248.128;35123 B13248.83;35337 B13248.107;35564 B13248.84;35931 B13248.154;36238 B13248.142;36334 B13248.108;36561 B13248.86;39278 B13248.126;41468 B13248.146;41616 B13248.109;41777 B13248.88;42165 B13248.120;42302 B13248.89;42534 B13248.110;42718 B13248.90;39295 B13248.129;41475 B13248.147;41623 B13248.111;41786 B13248.92;42183 B13248.121;42311 B13248.132;42542 B13248.112;42728 B13248.94;42341 B13248.127;42880 B13248.133;42983 B13248.113;43044 B13248.96;43158 B13248.122;43234 B13248.97;43299 B13248.114;43352 B13248.98"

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
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11395 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1930383) 67108864, degreeTerms% "11395 1;11400 -1;19317 -1;20741 -1;21244 -1;21464 -1;28053 -2;30200 -2;33795 -2;34562 -2;35841 -1;37789 -1;40530 -1;40800 -1;35104 -1;35550 -1;36226 -1;36545 -1;41469 -2;41788 -2;42303 -2;42730 -2;42882 -1;43045 -1;43235 -1;43353 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11400 B13248.66;19317 B13248.67;20741 B13248.68;21244 B13248.141;21464 B13248.70;28053 B13248.143;30200 B13248.72;33795 B13248.73;34562 B13248.74;28053 B13248.145;30200 B13248.76;33795 B13248.77;34562 B13248.78;35841 B13248.79;37789 B13248.80;40530 B13248.81;40800 B13248.82;35104 B13248.83;35550 B13248.84;36226 B13248.142;36545 B13248.86;41469 B13248.144;41788 B13248.88;42303 B13248.89;42730 B13248.90;41469 B13248.155;41788 B13248.92;42303 B13248.93;42730 B13248.94;42882 B13248.133;43045 B13248.96;43235 B13248.97;43353 B13248.98"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11395 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-146661) 8388608, degreeTerms% "11395 1;11399 -1;19798 -1;20741 -1;21344 -1;21464 -1;29337 -2;30200 -2;34180 -2;34562 -2;37594 -1;37789 -1;40682 -1;40800 -1;35330 -1;35550 -1;36325 -1;36545 -1;41625 -2;41788 -2;42544 -2;42730 -2;42984 -1;43045 -1;43300 -1;43353 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11399 B13248.66;19798 B13248.99;20741 B13248.68;21344 B13248.100;21464 B13248.70;29337 B13248.101;30200 B13248.72;34180 B13248.102;34562 B13248.74;29337 B13248.103;30200 B13248.76;34180 B13248.104;34562 B13248.78;37594 B13248.105;37789 B13248.80;40682 B13248.106;40800 B13248.82;35330 B13248.107;35550 B13248.84;36325 B13248.108;36545 B13248.86;41625 B13248.109;41788 B13248.88;42544 B13248.110;42730 B13248.90;41625 B13248.111;41788 B13248.92;42544 B13248.112;42730 B13248.94;42984 B13248.113;43045 B13248.96;43300 B13248.114;43353 B13248.98"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11395 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1307123) 67108864, degreeTerms% "11395 1;11398 -1;20988 -1;21244 -1;21344 -1;21464 -1;33269 -2;33795 -2;34180 -2;34562 -2;40439 -1;40530 -1;40682 -1;40800 -1;35942 -1;36226 -1;36325 -1;36545 -1;42168 -2;42303 -2;42544 -2;42730 -2;43159 -1;43235 -1;43300 -1;43353 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11398 B13248.66;20988 B13248.115;21244 B13248.141;21344 B13248.100;21464 B13248.70;33269 B13248.116;33795 B13248.73;34180 B13248.102;34562 B13248.74;33269 B13248.117;33795 B13248.77;34180 B13248.104;34562 B13248.78;40439 B13248.118;40530 B13248.81;40682 B13248.106;40800 B13248.82;35942 B13248.119;36226 B13248.142;36325 B13248.108;36545 B13248.86;42168 B13248.120;42303 B13248.89;42544 B13248.110;42730 B13248.90;42168 B13248.121;42303 B13248.93;42544 B13248.112;42730 B13248.94;43159 B13248.122;43235 B13248.97;43300 B13248.114;43353 B13248.98"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11395 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1162349) 67108864, degreeTerms% "11395 1;11397 -1;26708 -1;28053 -1;29337 -1;30200 -1;33269 -1;33795 -1;34180 -1;34562 -1;33871 -1;35841 -1;37594 -1;37789 -1;40439 -1;40530 -1;40682 -1;40800 -1;39309 -1;41469 -1;41625 -1;41788 -1;42168 -1;42303 -1;42544 -1;42730 -1;42374 -1;42882 -1;42984 -1;43045 -1;43159 -1;43235 -1;43300 -1;43353 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11397 B13248.123;26708 B13248.124;28053 B13248.143;29337 B13248.101;30200 B13248.72;33269 B13248.116;33795 B13248.73;34180 B13248.102;34562 B13248.74;33871 B13248.125;35841 B13248.79;37594 B13248.105;37789 B13248.80;40439 B13248.118;40530 B13248.81;40682 B13248.106;40800 B13248.82;39309 B13248.126;41469 B13248.144;41625 B13248.109;41788 B13248.88;42168 B13248.120;42303 B13248.89;42544 B13248.110;42730 B13248.90;42374 B13248.127;42882 B13248.133;42984 B13248.113;43045 B13248.96;43159 B13248.122;43235 B13248.97;43300 B13248.114;43353 B13248.98"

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

noncomputable def row13 : WeightedRow := ⟨mkRat (-1162349) 67108864, degreeTerms% "11395 1;11397 -1;26708 -1;28053 -1;29337 -1;30200 -1;33269 -1;33795 -1;34180 -1;34562 -1;33871 -1;35841 -1;37594 -1;37789 -1;40439 -1;40530 -1;40682 -1;40800 -1;39309 -1;41469 -1;41625 -1;41788 -1;42168 -1;42303 -1;42544 -1;42730 -1;42374 -1;42882 -1;42984 -1;43045 -1;43159 -1;43235 -1;43300 -1;43353 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11395 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-945455) 67108864, degreeTerms% "11395 1;11396 -1;34878 -1;35104 -1;35330 -1;35550 -1;35942 -1;36226 -1;36325 -1;36545 -1;39309 -2;41469 -2;41625 -2;41788 -2;42168 -2;42303 -2;42544 -2;42730 -2;42374 -1;42882 -1;42984 -1;43045 -1;43159 -1;43235 -1;43300 -1;43353 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11396 B13248.66;34878 B13248.128;35104 B13248.83;35330 B13248.107;35550 B13248.84;35942 B13248.119;36226 B13248.142;36325 B13248.108;36545 B13248.86;39309 B13248.126;41469 B13248.144;41625 B13248.109;41788 B13248.88;42168 B13248.120;42303 B13248.89;42544 B13248.110;42730 B13248.90;39309 B13248.129;41469 B13248.155;41625 B13248.111;41788 B13248.92;42168 B13248.121;42303 B13248.93;42544 B13248.112;42730 B13248.94;42374 B13248.127;42882 B13248.133;42984 B13248.113;43045 B13248.96;43159 B13248.122;43235 B13248.97;43300 B13248.114;43353 B13248.98"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11401 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-340963) 67108864, degreeTerms% "11401 1;11407 -1;19319 -1;20743 -1;21248 -1;21465 -1;28055 -1;30201 -1;33796 -1;34563 -1;28058 -1;30202 -1;33797 -1;34564 -1;35843 -1;37790 -1;40531 -1;40802 -1;35108 -1;35555 -1;36232 -1;36549 -1;41473 -1;41790 -1;42305 -1;42732 -1;41478 -1;41791 -1;42307 -1;42733 -1;42884 -1;43047 -1;43239 -1;43355 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11407 B13248.66;19319 B13248.67;20743 B13248.68;21248 B13248.141;21465 B13248.70;28055 B13248.143;30201 B13248.72;33796 B13248.73;34563 B13248.74;28058 B13248.145;30202 B13248.76;33797 B13248.77;34564 B13248.78;35843 B13248.79;37790 B13248.80;40531 B13248.81;40802 B13248.82;35108 B13248.83;35555 B13248.84;36232 B13248.142;36549 B13248.86;41473 B13248.144;41790 B13248.88;42305 B13248.89;42732 B13248.90;41478 B13248.155;41791 B13248.92;42307 B13248.93;42733 B13248.94;42884 B13248.133;43047 B13248.96;43239 B13248.97;43355 B13248.98"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13376
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13392

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11401 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (139163) 16777216, degreeTerms% "11401 1;11406 -1;19775 -1;20743 -1;21316 -1;21465 -1;29288 -1;30201 -1;34124 -1;34563 -1;29298 -1;30202 -1;34145 -1;34564 -1;37583 -1;37790 -1;40676 -1;40802 -1;35319 -1;35555 -1;36312 -1;36549 -1;41611 -1;41790 -1;42528 -1;42732 -1;41626 -1;41791 -1;42545 -1;42733 -1;42986 -1;43047 -1;43302 -1;43355 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11406 B13248.66;19775 B13248.99;20743 B13248.68;21316 B13248.100;21465 B13248.70;29288 B13248.101;30201 B13248.72;34124 B13248.102;34563 B13248.74;29298 B13248.103;30202 B13248.76;34145 B13248.104;34564 B13248.78;37583 B13248.135;37790 B13248.80;40676 B13248.136;40802 B13248.82;35319 B13248.107;35555 B13248.84;36312 B13248.108;36549 B13248.86;41611 B13248.137;41790 B13248.88;42528 B13248.138;42732 B13248.90;41626 B13248.111;41791 B13248.92;42545 B13248.112;42733 B13248.94;42986 B13248.113;43047 B13248.96;43302 B13248.114;43355 B13248.98"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11401 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-167403) 16777216, degreeTerms% "11401 1;11405 -1;20989 -1;21248 -1;21316 -1;21465 -1;33270 -1;33796 -1;34124 -1;34563 -1;33271 -1;33797 -1;34145 -1;34564 -1;40440 -1;40531 -1;40676 -1;40802 -1;35945 -1;36232 -1;36312 -1;36549 -1;42170 -1;42305 -1;42528 -1;42732 -1;42172 -1;42307 -1;42545 -1;42733 -1;43163 -1;43239 -1;43302 -1;43355 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11405 B13248.66;20989 B13248.115;21248 B13248.141;21316 B13248.100;21465 B13248.70;33270 B13248.116;33796 B13248.73;34124 B13248.102;34563 B13248.74;33271 B13248.117;33797 B13248.77;34145 B13248.104;34564 B13248.78;40440 B13248.118;40531 B13248.81;40676 B13248.136;40802 B13248.82;35945 B13248.119;36232 B13248.142;36312 B13248.108;36549 B13248.86;42170 B13248.120;42305 B13248.89;42528 B13248.138;42732 B13248.90;42172 B13248.121;42307 B13248.93;42545 B13248.112;42733 B13248.94;43163 B13248.122;43239 B13248.97;43302 B13248.114;43355 B13248.98"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11401 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-554851) 33554432, degreeTerms% "11401 1;11404 -1;26669 -1;28055 -1;29288 -1;30201 -1;33270 -1;33796 -1;34124 -1;34563 -1;33850 -1;35843 -1;37583 -1;37790 -1;40440 -1;40531 -1;40676 -1;40802 -1;39282 -1;41473 -1;41611 -1;41790 -1;42170 -1;42305 -1;42528 -1;42732 -1;42353 -1;42884 -1;42986 -1;43047 -1;43163 -1;43239 -1;43302 -1;43355 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11404 B13248.66;26669 B13248.124;28055 B13248.143;29288 B13248.101;30201 B13248.72;33270 B13248.116;33796 B13248.73;34124 B13248.102;34563 B13248.74;33850 B13248.125;35843 B13248.79;37583 B13248.135;37790 B13248.80;40440 B13248.118;40531 B13248.81;40676 B13248.136;40802 B13248.82;39282 B13248.126;41473 B13248.144;41611 B13248.137;41790 B13248.88;42170 B13248.120;42305 B13248.89;42528 B13248.138;42732 B13248.90;42353 B13248.127;42884 B13248.133;42986 B13248.113;43047 B13248.96;43163 B13248.122;43239 B13248.97;43302 B13248.114;43355 B13248.98"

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

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11401 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (386647) 67108864, degreeTerms% "11401 1;11403 -1;26709 -1;28058 -1;29298 -1;30202 -1;33271 -1;33797 -1;34145 -1;34564 -1;33850 -1;35843 -1;37583 -1;37790 -1;40440 -1;40531 -1;40676 -1;40802 -1;39315 -1;41478 -1;41626 -1;41791 -1;42172 -1;42307 -1;42545 -1;42733 -1;42353 -1;42884 -1;42986 -1;43047 -1;43163 -1;43239 -1;43302 -1;43355 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11403 B13248.66;26709 B13248.134;28058 B13248.145;29298 B13248.103;30202 B13248.76;33271 B13248.117;33797 B13248.77;34145 B13248.104;34564 B13248.78;33850 B13248.125;35843 B13248.79;37583 B13248.135;37790 B13248.80;40440 B13248.118;40531 B13248.81;40676 B13248.136;40802 B13248.82;39315 B13248.129;41478 B13248.155;41626 B13248.111;41791 B13248.92;42172 B13248.121;42307 B13248.93;42545 B13248.112;42733 B13248.94;42353 B13248.127;42884 B13248.133;42986 B13248.113;43047 B13248.96;43163 B13248.122;43239 B13248.97;43302 B13248.114;43355 B13248.98"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11401 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (5371) 2097152, degreeTerms% "11401 1;11402 -1;34881 -1;35108 -1;35319 -1;35555 -1;35945 -1;36232 -1;36312 -1;36549 -1;39282 -1;41473 -1;41611 -1;41790 -1;42170 -1;42305 -1;42528 -1;42732 -1;39315 -1;41478 -1;41626 -1;41791 -1;42172 -1;42307 -1;42545 -1;42733 -1;42353 -1;42884 -1;42986 -1;43047 -1;43163 -1;43239 -1;43302 -1;43355 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11402 B13248.66;34881 B13248.128;35108 B13248.83;35319 B13248.107;35555 B13248.84;35945 B13248.119;36232 B13248.142;36312 B13248.108;36549 B13248.86;39282 B13248.126;41473 B13248.144;41611 B13248.137;41790 B13248.88;42170 B13248.120;42305 B13248.89;42528 B13248.138;42732 B13248.90;39315 B13248.129;41478 B13248.155;41626 B13248.111;41791 B13248.92;42172 B13248.121;42307 B13248.93;42545 B13248.112;42733 B13248.94;42353 B13248.127;42884 B13248.133;42986 B13248.113;43047 B13248.96;43163 B13248.122;43239 B13248.97;43302 B13248.114;43355 B13248.98"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11408 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-625239) 67108864, degreeTerms% "11408 1;11413 -1;19320 -1;20744 -1;21249 -1;21466 -1;28059 -2;30204 -2;33798 -2;34565 -2;35845 -1;37792 -1;40532 -1;40803 -1;35107 -1;35553 -1;36231 -1;36548 -1;41476 -2;41792 -2;42306 -2;42734 -2;42886 -1;43048 -1;43240 -1;43356 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11413 B13248.66;19320 B13248.67;20744 B13248.68;21249 B13248.141;21466 B13248.70;28059 B13248.143;30204 B13248.72;33798 B13248.73;34565 B13248.74;28059 B13248.145;30204 B13248.76;33798 B13248.77;34565 B13248.78;35845 B13248.79;37792 B13248.80;40532 B13248.81;40803 B13248.82;35107 B13248.83;35553 B13248.84;36231 B13248.142;36548 B13248.86;41476 B13248.144;41792 B13248.88;42306 B13248.89;42734 B13248.90;41476 B13248.155;41792 B13248.92;42306 B13248.93;42734 B13248.94;42886 B13248.133;43048 B13248.96;43240 B13248.97;43356 B13248.98"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11408 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-609349) 67108864, degreeTerms% "11408 1;11412 -1;19782 -1;20744 -1;21330 -1;21466 -1;29315 -2;30204 -2;34154 -2;34565 -2;37595 -1;37792 -1;40683 -1;40803 -1;35305 -1;35553 -1;36304 -1;36548 -1;41619 -2;41792 -2;42537 -2;42734 -2;42987 -1;43048 -1;43303 -1;43356 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11412 B13248.66;19782 B13248.99;20744 B13248.68;21330 B13248.100;21466 B13248.70;29315 B13248.101;30204 B13248.72;34154 B13248.102;34565 B13248.74;29315 B13248.103;30204 B13248.76;34154 B13248.104;34565 B13248.78;37595 B13248.105;37792 B13248.80;40683 B13248.106;40803 B13248.82;35305 B13248.107;35553 B13248.84;36304 B13248.108;36548 B13248.86;41619 B13248.137;41792 B13248.88;42537 B13248.138;42734 B13248.90;41619 B13248.139;41792 B13248.92;42537 B13248.140;42734 B13248.94;42987 B13248.113;43048 B13248.96;43303 B13248.114;43356 B13248.98"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11408 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-755609) 33554432, degreeTerms% "11408 1;11411 -1;20990 -1;21249 -1;21330 -1;21466 -1;33272 -2;33798 -2;34154 -2;34565 -2;40441 -1;40532 -1;40683 -1;40803 -1;35944 -1;36231 -1;36304 -1;36548 -1;42171 -2;42306 -2;42537 -2;42734 -2;43164 -1;43240 -1;43303 -1;43356 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11411 B13248.66;20990 B13248.115;21249 B13248.141;21330 B13248.100;21466 B13248.70;33272 B13248.116;33798 B13248.73;34154 B13248.102;34565 B13248.74;33272 B13248.117;33798 B13248.77;34154 B13248.104;34565 B13248.78;40441 B13248.118;40532 B13248.81;40683 B13248.106;40803 B13248.82;35944 B13248.119;36231 B13248.142;36304 B13248.108;36548 B13248.86;42171 B13248.120;42306 B13248.89;42537 B13248.138;42734 B13248.90;42171 B13248.121;42306 B13248.93;42537 B13248.140;42734 B13248.94;43164 B13248.122;43240 B13248.97;43303 B13248.114;43356 B13248.98"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11408 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-682295) 33554432, degreeTerms% "11408 1;11410 -1;26710 -1;28059 -1;29315 -1;30204 -1;33272 -1;33798 -1;34154 -1;34565 -1;33873 -1;35845 -1;37595 -1;37792 -1;40441 -1;40532 -1;40683 -1;40803 -1;39310 -1;41476 -1;41619 -1;41792 -1;42171 -1;42306 -1;42537 -1;42734 -1;42377 -1;42886 -1;42987 -1;43048 -1;43164 -1;43240 -1;43303 -1;43356 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11410 B13248.123;26710 B13248.124;28059 B13248.143;29315 B13248.101;30204 B13248.72;33272 B13248.116;33798 B13248.73;34154 B13248.102;34565 B13248.74;33873 B13248.125;35845 B13248.79;37595 B13248.105;37792 B13248.80;40441 B13248.118;40532 B13248.81;40683 B13248.106;40803 B13248.82;39310 B13248.126;41476 B13248.144;41619 B13248.137;41792 B13248.88;42171 B13248.120;42306 B13248.89;42537 B13248.138;42734 B13248.90;42377 B13248.127;42886 B13248.133;42987 B13248.113;43048 B13248.96;43164 B13248.122;43240 B13248.97;43303 B13248.114;43356 B13248.98"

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

noncomputable def row9 : WeightedRow := ⟨mkRat (-682295) 33554432, degreeTerms% "11408 1;11410 -1;26710 -1;28059 -1;29315 -1;30204 -1;33272 -1;33798 -1;34154 -1;34565 -1;33873 -1;35845 -1;37595 -1;37792 -1;40441 -1;40532 -1;40683 -1;40803 -1;39310 -1;41476 -1;41619 -1;41792 -1;42171 -1;42306 -1;42537 -1;42734 -1;42377 -1;42886 -1;42987 -1;43048 -1;43164 -1;43240 -1;43303 -1;43356 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11408 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1009349) 67108864, degreeTerms% "11408 1;11409 -1;34880 -1;35107 -1;35305 -1;35553 -1;35944 -1;36231 -1;36304 -1;36548 -1;39310 -2;41476 -2;41619 -2;41792 -2;42171 -2;42306 -2;42537 -2;42734 -2;42377 -1;42886 -1;42987 -1;43048 -1;43164 -1;43240 -1;43303 -1;43356 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11409 B13248.66;34880 B13248.128;35107 B13248.83;35305 B13248.107;35553 B13248.84;35944 B13248.119;36231 B13248.142;36304 B13248.108;36548 B13248.86;39310 B13248.126;41476 B13248.144;41619 B13248.137;41792 B13248.88;42171 B13248.120;42306 B13248.89;42537 B13248.138;42734 B13248.90;39310 B13248.129;41476 B13248.155;41619 B13248.139;41792 B13248.92;42171 B13248.121;42306 B13248.93;42537 B13248.140;42734 B13248.94;42377 B13248.127;42886 B13248.133;42987 B13248.113;43048 B13248.96;43164 B13248.122;43240 B13248.97;43303 B13248.114;43356 B13248.98"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11414 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-205741) 33554432, degreeTerms% "11414 1;11420 -1;19321 -1;20746 -1;21246 -1;21467 -1;28056 -1;30205 -1;33799 -1;34566 -1;28060 -1;30207 -1;33801 -1;34567 -1;35844 -1;37794 -1;40534 -1;40806 -1;35109 -1;35556 -1;36230 -1;36551 -1;41474 -1;41795 -1;42309 -1;42738 -1;41479 -1;41796 -1;42310 -1;42739 -1;42885 -1;43049 -1;43241 -1;43357 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11420 B13248.66;19321 B13248.67;20746 B13248.68;21246 B13248.141;21467 B13248.70;28056 B13248.143;30205 B13248.72;33799 B13248.73;34566 B13248.74;28060 B13248.145;30207 B13248.76;33801 B13248.77;34567 B13248.78;35844 B13248.79;37794 B13248.80;40534 B13248.81;40806 B13248.82;35109 B13248.83;35556 B13248.84;36230 B13248.142;36551 B13248.86;41474 B13248.144;41795 B13248.88;42309 B13248.89;42738 B13248.90;41479 B13248.155;41796 B13248.92;42310 B13248.93;42739 B13248.94;42885 B13248.133;43049 B13248.96;43241 B13248.97;43357 B13248.98"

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
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11414 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-462605) 33554432, degreeTerms% "11414 1;11419 -1;19799 -1;20746 -1;21345 -1;21467 -1;29338 -1;30205 -1;34181 -1;34566 -1;29340 -1;30207 -1;34183 -1;34567 -1;37597 -1;37794 -1;40686 -1;40806 -1;35332 -1;35556 -1;36328 -1;36551 -1;41629 -1;41795 -1;42549 -1;42738 -1;41630 -1;41796 -1;42550 -1;42739 -1;42990 -1;43049 -1;43304 -1;43357 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11419 B13248.66;19799 B13248.99;20746 B13248.68;21345 B13248.100;21467 B13248.70;29338 B13248.101;30205 B13248.72;34181 B13248.102;34566 B13248.74;29340 B13248.103;30207 B13248.76;34183 B13248.104;34567 B13248.78;37597 B13248.105;37794 B13248.80;40686 B13248.106;40806 B13248.82;35332 B13248.107;35556 B13248.84;36328 B13248.108;36551 B13248.86;41629 B13248.109;41795 B13248.88;42549 B13248.110;42738 B13248.90;41630 B13248.111;41796 B13248.92;42550 B13248.112;42739 B13248.94;42990 B13248.113;43049 B13248.96;43304 B13248.114;43357 B13248.98"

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
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11414 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-167053) 16777216, degreeTerms% "11414 1;11418 -1;20967 -1;21246 -1;21345 -1;21467 -1;33273 -1;33799 -1;34181 -1;34566 -1;33275 -1;33801 -1;34183 -1;34567 -1;40443 -1;40534 -1;40686 -1;40806 -1;35929 -1;36230 -1;36328 -1;36551 -1;42174 -1;42309 -1;42549 -1;42738 -1;42175 -1;42310 -1;42550 -1;42739 -1;43165 -1;43241 -1;43304 -1;43357 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11418 B13248.66;20967 B13248.115;21246 B13248.141;21345 B13248.100;21467 B13248.70;33273 B13248.116;33799 B13248.73;34181 B13248.102;34566 B13248.74;33275 B13248.117;33801 B13248.77;34183 B13248.104;34567 B13248.78;40443 B13248.118;40534 B13248.81;40686 B13248.106;40806 B13248.82;35929 B13248.119;36230 B13248.142;36328 B13248.108;36551 B13248.86;42174 B13248.120;42309 B13248.89;42549 B13248.110;42738 B13248.90;42175 B13248.121;42310 B13248.93;42550 B13248.112;42739 B13248.94;43165 B13248.122;43241 B13248.97;43304 B13248.114;43357 B13248.98"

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
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11414 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1969467) 67108864, degreeTerms% "11414 1;11417 -1;26678 -1;28056 -1;29338 -1;30205 -1;33273 -1;33799 -1;34181 -1;34566 -1;33858 -1;35844 -1;37597 -1;37794 -1;40443 -1;40534 -1;40686 -1;40806 -1;39292 -1;41474 -1;41629 -1;41795 -1;42174 -1;42309 -1;42549 -1;42738 -1;42369 -1;42885 -1;42990 -1;43049 -1;43165 -1;43241 -1;43304 -1;43357 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11417 B13248.66;26678 B13248.124;28056 B13248.143;29338 B13248.101;30205 B13248.72;33273 B13248.116;33799 B13248.73;34181 B13248.102;34566 B13248.74;33858 B13248.125;35844 B13248.79;37597 B13248.105;37794 B13248.80;40443 B13248.118;40534 B13248.81;40686 B13248.106;40806 B13248.82;39292 B13248.126;41474 B13248.144;41629 B13248.109;41795 B13248.88;42174 B13248.120;42309 B13248.89;42549 B13248.110;42738 B13248.90;42369 B13248.127;42885 B13248.133;42990 B13248.113;43049 B13248.96;43165 B13248.122;43241 B13248.97;43304 B13248.114;43357 B13248.98"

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
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11414 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-633371) 16777216, degreeTerms% "11414 1;11416 -1;26711 -1;28060 -1;29340 -1;30207 -1;33275 -1;33801 -1;34183 -1;34567 -1;33858 -1;35844 -1;37597 -1;37794 -1;40443 -1;40534 -1;40686 -1;40806 -1;39316 -1;41479 -1;41630 -1;41796 -1;42175 -1;42310 -1;42550 -1;42739 -1;42369 -1;42885 -1;42990 -1;43049 -1;43165 -1;43241 -1;43304 -1;43357 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11416 B13248.66;26711 B13248.134;28060 B13248.145;29340 B13248.103;30207 B13248.76;33275 B13248.117;33801 B13248.77;34183 B13248.104;34567 B13248.78;33858 B13248.125;35844 B13248.79;37597 B13248.105;37794 B13248.80;40443 B13248.118;40534 B13248.81;40686 B13248.106;40806 B13248.82;39316 B13248.129;41479 B13248.155;41630 B13248.111;41796 B13248.92;42175 B13248.121;42310 B13248.93;42550 B13248.112;42739 B13248.94;42369 B13248.127;42885 B13248.133;42990 B13248.113;43049 B13248.96;43165 B13248.122;43241 B13248.97;43304 B13248.114;43357 B13248.98"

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

end EN.Certificate.ReplayDegreeRows.Rows13392
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13408

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11414 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2307497) 67108864, degreeTerms% "11414 1;11415 -1;34882 -1;35109 -1;35332 -1;35556 -1;35929 -1;36230 -1;36328 -1;36551 -1;39292 -1;41474 -1;41629 -1;41795 -1;42174 -1;42309 -1;42549 -1;42738 -1;39316 -1;41479 -1;41630 -1;41796 -1;42175 -1;42310 -1;42550 -1;42739 -1;42369 -1;42885 -1;42990 -1;43049 -1;43165 -1;43241 -1;43304 -1;43357 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11415 B13248.66;34882 B13248.128;35109 B13248.83;35332 B13248.107;35556 B13248.84;35929 B13248.119;36230 B13248.142;36328 B13248.108;36551 B13248.86;39292 B13248.126;41474 B13248.144;41629 B13248.109;41795 B13248.88;42174 B13248.120;42309 B13248.89;42549 B13248.110;42738 B13248.90;39316 B13248.129;41479 B13248.155;41630 B13248.111;41796 B13248.92;42175 B13248.121;42310 B13248.93;42550 B13248.112;42739 B13248.94;42369 B13248.127;42885 B13248.133;42990 B13248.113;43049 B13248.96;43165 B13248.122;43241 B13248.97;43304 B13248.114;43357 B13248.98"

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
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11421 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-850427) 33554432, degreeTerms% "11421 1;11427 -1;19326 -1;20747 -1;21250 -1;21468 -1;28061 -1;30208 -1;33803 -1;34569 -1;28065 -1;30215 -1;33810 -1;34577 -1;35852 -1;37795 -1;40535 -1;40813 -1;35129 -1;35571 -1;36245 -1;36574 -1;41480 -1;41805 -1;42313 -1;42749 -1;41483 -1;41812 -1;42318 -1;42757 -1;42887 -1;43054 -1;43260 -1;43358 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11427 B13248.66;19326 B13248.67;20747 B13248.68;21250 B13248.69;21468 B13248.70;28061 B13248.71;30208 B13248.72;33803 B13248.73;34569 B13248.74;28065 B13248.75;30215 B13248.76;33810 B13248.77;34577 B13248.78;35852 B13248.79;37795 B13248.80;40535 B13248.81;40813 B13248.82;35129 B13248.83;35571 B13248.84;36245 B13248.85;36574 B13248.86;41480 B13248.87;41805 B13248.88;42313 B13248.89;42749 B13248.90;41483 B13248.91;41812 B13248.92;42318 B13248.132;42757 B13248.94;42887 B13248.133;43054 B13248.96;43260 B13248.97;43358 B13248.98"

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
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11421 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1493757) 67108864, degreeTerms% "11421 1;11426 -1;19768 -1;20747 -1;21309 -1;21468 -1;29281 -1;30208 -1;34117 -1;34569 -1;29292 -1;30215 -1;34140 -1;34577 -1;37576 -1;37795 -1;40671 -1;40813 -1;35316 -1;35571 -1;36309 -1;36574 -1;41607 -1;41805 -1;42524 -1;42749 -1;41625 -1;41812 -1;42544 -1;42757 -1;42997 -1;43054 -1;43305 -1;43358 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11426 B13248.66;19768 B13248.99;20747 B13248.68;21309 B13248.100;21468 B13248.70;29281 B13248.101;30208 B13248.72;34117 B13248.102;34569 B13248.74;29292 B13248.103;30215 B13248.76;34140 B13248.104;34577 B13248.78;37576 B13248.135;37795 B13248.80;40671 B13248.136;40813 B13248.82;35316 B13248.107;35571 B13248.84;36309 B13248.108;36574 B13248.86;41607 B13248.137;41805 B13248.88;42524 B13248.138;42749 B13248.90;41625 B13248.139;41812 B13248.92;42544 B13248.140;42757 B13248.94;42997 B13248.113;43054 B13248.96;43305 B13248.114;43358 B13248.98"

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
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11421 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1412483) 67108864, degreeTerms% "11421 1;11425 -1;20991 -1;21250 -1;21309 -1;21468 -1;33277 -1;33803 -1;34117 -1;34569 -1;33284 -1;33810 -1;34140 -1;34577 -1;40445 -1;40535 -1;40671 -1;40813 -1;35956 -1;36245 -1;36309 -1;36574 -1;42187 -1;42313 -1;42524 -1;42749 -1;42202 -1;42318 -1;42544 -1;42757 -1;43184 -1;43260 -1;43305 -1;43358 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11425 B13248.66;20991 B13248.115;21250 B13248.69;21309 B13248.100;21468 B13248.70;33277 B13248.116;33803 B13248.73;34117 B13248.102;34569 B13248.74;33284 B13248.117;33810 B13248.77;34140 B13248.104;34577 B13248.78;40445 B13248.118;40535 B13248.81;40671 B13248.136;40813 B13248.82;35956 B13248.119;36245 B13248.85;36309 B13248.108;36574 B13248.86;42187 B13248.120;42313 B13248.89;42524 B13248.138;42749 B13248.90;42202 B13248.121;42318 B13248.132;42544 B13248.140;42757 B13248.94;43184 B13248.122;43260 B13248.97;43305 B13248.114;43358 B13248.98"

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
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11421 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-751459) 33554432, degreeTerms% "11421 1;11424 -1;26663 -1;28061 -1;29281 -1;30208 -1;33277 -1;33803 -1;34117 -1;34569 -1;33843 -1;35852 -1;37576 -1;37795 -1;40445 -1;40535 -1;40671 -1;40813 -1;39279 -1;41480 -1;41607 -1;41805 -1;42187 -1;42313 -1;42524 -1;42749 -1;42347 -1;42887 -1;42997 -1;43054 -1;43184 -1;43260 -1;43305 -1;43358 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11424 B13248.66;26663 B13248.124;28061 B13248.71;29281 B13248.101;30208 B13248.72;33277 B13248.116;33803 B13248.73;34117 B13248.102;34569 B13248.74;33843 B13248.125;35852 B13248.79;37576 B13248.135;37795 B13248.80;40445 B13248.118;40535 B13248.81;40671 B13248.136;40813 B13248.82;39279 B13248.126;41480 B13248.87;41607 B13248.137;41805 B13248.88;42187 B13248.120;42313 B13248.89;42524 B13248.138;42749 B13248.90;42347 B13248.127;42887 B13248.133;42997 B13248.113;43054 B13248.96;43184 B13248.122;43260 B13248.97;43305 B13248.114;43358 B13248.98"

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
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11421 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-721519) 33554432, degreeTerms% "11421 1;11423 -1;26712 -1;28065 -1;29292 -1;30215 -1;33284 -1;33810 -1;34140 -1;34577 -1;33843 -1;35852 -1;37576 -1;37795 -1;40445 -1;40535 -1;40671 -1;40813 -1;39342 -1;41483 -1;41625 -1;41812 -1;42202 -1;42318 -1;42544 -1;42757 -1;42347 -1;42887 -1;42997 -1;43054 -1;43184 -1;43260 -1;43305 -1;43358 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11423 B13248.66;26712 B13248.134;28065 B13248.75;29292 B13248.103;30215 B13248.76;33284 B13248.117;33810 B13248.77;34140 B13248.104;34577 B13248.78;33843 B13248.125;35852 B13248.79;37576 B13248.135;37795 B13248.80;40445 B13248.118;40535 B13248.81;40671 B13248.136;40813 B13248.82;39342 B13248.129;41483 B13248.91;41625 B13248.139;41812 B13248.92;42202 B13248.121;42318 B13248.132;42544 B13248.140;42757 B13248.94;42347 B13248.127;42887 B13248.133;42997 B13248.113;43054 B13248.96;43184 B13248.122;43260 B13248.97;43305 B13248.114;43358 B13248.98"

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
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11421 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-753645) 33554432, degreeTerms% "11421 1;11422 -1;34896 -1;35129 -1;35316 -1;35571 -1;35956 -1;36245 -1;36309 -1;36574 -1;39279 -1;41480 -1;41607 -1;41805 -1;42187 -1;42313 -1;42524 -1;42749 -1;39342 -1;41483 -1;41625 -1;41812 -1;42202 -1;42318 -1;42544 -1;42757 -1;42347 -1;42887 -1;42997 -1;43054 -1;43184 -1;43260 -1;43305 -1;43358 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11422 B13248.66;34896 B13248.128;35129 B13248.83;35316 B13248.107;35571 B13248.84;35956 B13248.119;36245 B13248.85;36309 B13248.108;36574 B13248.86;39279 B13248.126;41480 B13248.87;41607 B13248.137;41805 B13248.88;42187 B13248.120;42313 B13248.89;42524 B13248.138;42749 B13248.90;39342 B13248.129;41483 B13248.91;41625 B13248.139;41812 B13248.92;42202 B13248.121;42318 B13248.132;42544 B13248.140;42757 B13248.94;42347 B13248.127;42887 B13248.133;42997 B13248.113;43054 B13248.96;43184 B13248.122;43260 B13248.97;43305 B13248.114;43358 B13248.98"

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
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11428 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1103933) 33554432, degreeTerms% "11428 1;11433 -1;19327 -1;20748 -1;21251 -1;21469 -1;28062 -2;30209 -2;33804 -2;34571 -2;35854 -1;37796 -1;40536 -1;40814 -1;35130 -1;35572 -1;36246 -1;36575 -1;41481 -2;41806 -2;42314 -2;42750 -2;42888 -1;43055 -1;43261 -1;43359 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11433 B13248.66;19327 B13248.67;20748 B13248.68;21251 B13248.69;21469 B13248.70;28062 B13248.71;30209 B13248.72;33804 B13248.73;34571 B13248.74;28062 B13248.75;30209 B13248.76;33804 B13248.77;34571 B13248.78;35854 B13248.79;37796 B13248.80;40536 B13248.81;40814 B13248.82;35130 B13248.83;35572 B13248.84;36246 B13248.85;36575 B13248.86;41481 B13248.87;41806 B13248.88;42314 B13248.148;42750 B13248.90;41481 B13248.91;41806 B13248.92;42314 B13248.132;42750 B13248.94;42888 B13248.95;43055 B13248.96;43261 B13248.97;43359 B13248.98"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11428 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1428879) 67108864, degreeTerms% "11428 1;11432 -1;19769 -1;20748 -1;21310 -1;21469 -1;29282 -2;30209 -2;34119 -2;34571 -2;37577 -1;37796 -1;40672 -1;40814 -1;35317 -1;35572 -1;36310 -1;36575 -1;41609 -2;41806 -2;42526 -2;42750 -2;42998 -1;43055 -1;43306 -1;43359 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11432 B13248.66;19769 B13248.99;20748 B13248.68;21310 B13248.100;21469 B13248.70;29282 B13248.101;30209 B13248.72;34119 B13248.102;34571 B13248.74;29282 B13248.103;30209 B13248.76;34119 B13248.104;34571 B13248.78;37577 B13248.135;37796 B13248.80;40672 B13248.136;40814 B13248.82;35317 B13248.107;35572 B13248.84;36310 B13248.108;36575 B13248.86;41609 B13248.137;41806 B13248.88;42526 B13248.138;42750 B13248.90;41609 B13248.139;41806 B13248.92;42526 B13248.140;42750 B13248.94;42998 B13248.113;43055 B13248.96;43306 B13248.114;43359 B13248.98"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11428 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-953455) 33554432, degreeTerms% "11428 1;11431 -1;20992 -1;21251 -1;21310 -1;21469 -1;33278 -2;33804 -2;34119 -2;34571 -2;40446 -1;40536 -1;40672 -1;40814 -1;35957 -1;36246 -1;36310 -1;36575 -1;42189 -2;42314 -2;42526 -2;42750 -2;43185 -1;43261 -1;43306 -1;43359 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11431 B13248.66;20992 B13248.115;21251 B13248.69;21310 B13248.100;21469 B13248.70;33278 B13248.116;33804 B13248.73;34119 B13248.102;34571 B13248.74;33278 B13248.117;33804 B13248.77;34119 B13248.104;34571 B13248.78;40446 B13248.118;40536 B13248.81;40672 B13248.136;40814 B13248.82;35957 B13248.119;36246 B13248.85;36310 B13248.108;36575 B13248.86;42189 B13248.120;42314 B13248.148;42526 B13248.138;42750 B13248.90;42189 B13248.121;42314 B13248.132;42526 B13248.140;42750 B13248.94;43185 B13248.122;43261 B13248.97;43306 B13248.114;43359 B13248.98"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11428 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-450903) 16777216, degreeTerms% "11428 1;11430 -1;26670 -1;28062 -1;29282 -1;30209 -1;33278 -1;33804 -1;34119 -1;34571 -1;33846 -1;35854 -1;37577 -1;37796 -1;40446 -1;40536 -1;40672 -1;40814 -1;39288 -1;41481 -1;41609 -1;41806 -1;42189 -1;42314 -1;42526 -1;42750 -1;42350 -1;42888 -1;42998 -1;43055 -1;43185 -1;43261 -1;43306 -1;43359 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11430 B13248.123;26670 B13248.124;28062 B13248.71;29282 B13248.101;30209 B13248.72;33278 B13248.116;33804 B13248.73;34119 B13248.102;34571 B13248.74;33846 B13248.125;35854 B13248.79;37577 B13248.135;37796 B13248.80;40446 B13248.118;40536 B13248.81;40672 B13248.136;40814 B13248.82;39288 B13248.126;41481 B13248.87;41609 B13248.137;41806 B13248.88;42189 B13248.120;42314 B13248.148;42526 B13248.138;42750 B13248.90;42350 B13248.127;42888 B13248.95;42998 B13248.113;43055 B13248.96;43185 B13248.122;43261 B13248.97;43306 B13248.114;43359 B13248.98"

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

noncomputable def row11 : WeightedRow := ⟨mkRat (-450903) 16777216, degreeTerms% "11428 1;11430 -1;26670 -1;28062 -1;29282 -1;30209 -1;33278 -1;33804 -1;34119 -1;34571 -1;33846 -1;35854 -1;37577 -1;37796 -1;40446 -1;40536 -1;40672 -1;40814 -1;39288 -1;41481 -1;41609 -1;41806 -1;42189 -1;42314 -1;42526 -1;42750 -1;42350 -1;42888 -1;42998 -1;43055 -1;43185 -1;43261 -1;43306 -1;43359 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11428 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-107767) 4194304, degreeTerms% "11428 1;11429 -1;34897 -1;35130 -1;35317 -1;35572 -1;35957 -1;36246 -1;36310 -1;36575 -1;39288 -2;41481 -2;41609 -2;41806 -2;42189 -2;42314 -2;42526 -2;42750 -2;42350 -1;42888 -1;42998 -1;43055 -1;43185 -1;43261 -1;43306 -1;43359 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11429 B13248.66;34897 B13248.128;35130 B13248.83;35317 B13248.107;35572 B13248.84;35957 B13248.119;36246 B13248.85;36310 B13248.108;36575 B13248.86;39288 B13248.126;41481 B13248.87;41609 B13248.137;41806 B13248.88;42189 B13248.120;42314 B13248.148;42526 B13248.138;42750 B13248.90;39288 B13248.129;41481 B13248.91;41609 B13248.139;41806 B13248.92;42189 B13248.121;42314 B13248.132;42526 B13248.140;42750 B13248.94;42350 B13248.127;42888 B13248.95;42998 B13248.113;43055 B13248.96;43185 B13248.122;43261 B13248.97;43306 B13248.114;43359 B13248.98"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11434 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1024695) 33554432, degreeTerms% "11434 1;11440 -1;19328 -1;20749 -1;21252 -1;21470 -1;28063 -1;30211 -1;33805 -1;34572 -1;28066 -1;30217 -1;33811 -1;34578 -1;35856 -1;37798 -1;40537 -1;40815 -1;35126 -1;35568 -1;36241 -1;36570 -1;41481 -1;41807 -1;42314 -1;42751 -1;41484 -1;41813 -1;42319 -1;42758 -1;42889 -1;43056 -1;43262 -1;43360 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11440 B13248.66;19328 B13248.67;20749 B13248.68;21252 B13248.69;21470 B13248.70;28063 B13248.71;30211 B13248.72;33805 B13248.73;34572 B13248.74;28066 B13248.75;30217 B13248.76;33811 B13248.77;34578 B13248.78;35856 B13248.79;37798 B13248.80;40537 B13248.81;40815 B13248.82;35126 B13248.83;35568 B13248.84;36241 B13248.85;36570 B13248.86;41481 B13248.130;41807 B13248.88;42314 B13248.89;42751 B13248.90;41484 B13248.91;41813 B13248.92;42319 B13248.93;42758 B13248.94;42889 B13248.95;43056 B13248.96;43262 B13248.97;43360 B13248.98"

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
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11434 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-796637) 67108864, degreeTerms% "11434 1;11439 -1;19770 -1;20749 -1;21312 -1;21470 -1;29284 -1;30211 -1;34120 -1;34572 -1;29294 -1;30217 -1;34141 -1;34578 -1;37579 -1;37798 -1;40673 -1;40815 -1;35303 -1;35568 -1;36302 -1;36570 -1;41608 -1;41807 -1;42525 -1;42751 -1;41618 -1;41813 -1;42536 -1;42758 -1;42999 -1;43056 -1;43307 -1;43360 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11439 B13248.66;19770 B13248.99;20749 B13248.68;21312 B13248.100;21470 B13248.70;29284 B13248.101;30211 B13248.72;34120 B13248.102;34572 B13248.74;29294 B13248.103;30217 B13248.76;34141 B13248.104;34578 B13248.78;37579 B13248.135;37798 B13248.80;40673 B13248.136;40815 B13248.82;35303 B13248.107;35568 B13248.84;36302 B13248.108;36570 B13248.86;41608 B13248.137;41807 B13248.88;42525 B13248.138;42751 B13248.90;41618 B13248.139;41813 B13248.92;42536 B13248.140;42758 B13248.94;42999 B13248.113;43056 B13248.96;43307 B13248.114;43360 B13248.98"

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
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11434 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2909067) 67108864, degreeTerms% "11434 1;11438 -1;20993 -1;21252 -1;21312 -1;21470 -1;33279 -1;33805 -1;34120 -1;34572 -1;33285 -1;33811 -1;34141 -1;34578 -1;40447 -1;40537 -1;40673 -1;40815 -1;35954 -1;36241 -1;36302 -1;36570 -1;42188 -1;42314 -1;42525 -1;42751 -1;42196 -1;42319 -1;42536 -1;42758 -1;43186 -1;43262 -1;43307 -1;43360 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11438 B13248.66;20993 B13248.115;21252 B13248.69;21312 B13248.100;21470 B13248.70;33279 B13248.116;33805 B13248.73;34120 B13248.102;34572 B13248.74;33285 B13248.117;33811 B13248.77;34141 B13248.104;34578 B13248.78;40447 B13248.118;40537 B13248.81;40673 B13248.136;40815 B13248.82;35954 B13248.119;36241 B13248.85;36302 B13248.108;36570 B13248.86;42188 B13248.120;42314 B13248.89;42525 B13248.138;42751 B13248.90;42196 B13248.121;42319 B13248.93;42536 B13248.140;42758 B13248.94;43186 B13248.122;43262 B13248.97;43307 B13248.114;43360 B13248.98"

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

end EN.Certificate.ReplayDegreeRows.Rows13408
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13424

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11434 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-613319) 33554432, degreeTerms% "11434 1;11437 -1;26671 -1;28063 -1;29284 -1;30211 -1;33279 -1;33805 -1;34120 -1;34572 -1;33852 -1;35856 -1;37579 -1;37798 -1;40447 -1;40537 -1;40673 -1;40815 -1;39283 -1;41481 -1;41608 -1;41807 -1;42188 -1;42314 -1;42525 -1;42751 -1;42356 -1;42889 -1;42999 -1;43056 -1;43186 -1;43262 -1;43307 -1;43360 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11437 B13248.66;26671 B13248.124;28063 B13248.71;29284 B13248.101;30211 B13248.72;33279 B13248.116;33805 B13248.73;34120 B13248.102;34572 B13248.74;33852 B13248.125;35856 B13248.79;37579 B13248.135;37798 B13248.80;40447 B13248.118;40537 B13248.81;40673 B13248.136;40815 B13248.82;39283 B13248.126;41481 B13248.130;41608 B13248.137;41807 B13248.88;42188 B13248.120;42314 B13248.89;42525 B13248.138;42751 B13248.90;42356 B13248.127;42889 B13248.95;42999 B13248.113;43056 B13248.96;43186 B13248.122;43262 B13248.97;43307 B13248.114;43360 B13248.98"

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

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11434 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-495179) 33554432, degreeTerms% "11434 1;11436 -1;26713 -1;28066 -1;29294 -1;30217 -1;33285 -1;33811 -1;34141 -1;34578 -1;33852 -1;35856 -1;37579 -1;37798 -1;40447 -1;40537 -1;40673 -1;40815 -1;39322 -1;41484 -1;41618 -1;41813 -1;42196 -1;42319 -1;42536 -1;42758 -1;42356 -1;42889 -1;42999 -1;43056 -1;43186 -1;43262 -1;43307 -1;43360 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11436 B13248.66;26713 B13248.134;28066 B13248.75;29294 B13248.103;30217 B13248.76;33285 B13248.117;33811 B13248.77;34141 B13248.104;34578 B13248.78;33852 B13248.125;35856 B13248.79;37579 B13248.135;37798 B13248.80;40447 B13248.118;40537 B13248.81;40673 B13248.136;40815 B13248.82;39322 B13248.129;41484 B13248.91;41618 B13248.139;41813 B13248.92;42196 B13248.121;42319 B13248.93;42536 B13248.140;42758 B13248.94;42356 B13248.127;42889 B13248.95;42999 B13248.113;43056 B13248.96;43186 B13248.122;43262 B13248.97;43307 B13248.114;43360 B13248.98"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11434 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2685205) 67108864, degreeTerms% "11434 1;11435 -1;34893 -1;35126 -1;35303 -1;35568 -1;35954 -1;36241 -1;36302 -1;36570 -1;39283 -1;41481 -1;41608 -1;41807 -1;42188 -1;42314 -1;42525 -1;42751 -1;39322 -1;41484 -1;41618 -1;41813 -1;42196 -1;42319 -1;42536 -1;42758 -1;42356 -1;42889 -1;42999 -1;43056 -1;43186 -1;43262 -1;43307 -1;43360 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11435 B13248.66;34893 B13248.128;35126 B13248.83;35303 B13248.107;35568 B13248.84;35954 B13248.119;36241 B13248.85;36302 B13248.108;36570 B13248.86;39283 B13248.126;41481 B13248.130;41608 B13248.137;41807 B13248.88;42188 B13248.120;42314 B13248.89;42525 B13248.138;42751 B13248.90;39322 B13248.129;41484 B13248.91;41618 B13248.139;41813 B13248.92;42196 B13248.121;42319 B13248.93;42536 B13248.140;42758 B13248.94;42356 B13248.127;42889 B13248.95;42999 B13248.113;43056 B13248.96;43186 B13248.122;43262 B13248.97;43307 B13248.114;43360 B13248.98"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11441 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-603769) 67108864, degreeTerms% "11441 1;11447 -1;19329 -1;20750 -1;21253 -1;21471 -1;28062 -1;30212 -1;33806 -1;34573 -1;28069 -1;30220 -1;33814 -1;34580 -1;35853 -1;37800 -1;40539 -1;40819 -1;35131 -1;35573 -1;36247 -1;36577 -1;41481 -1;41810 -1;42316 -1;42755 -1;41488 -1;41817 -1;42324 -1;42763 -1;42889 -1;43060 -1;43263 -1;43361 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11447 B13248.66;19329 B13248.67;20750 B13248.68;21253 B13248.69;21471 B13248.70;28062 B13248.143;30212 B13248.72;33806 B13248.73;34573 B13248.74;28069 B13248.75;30220 B13248.76;33814 B13248.77;34580 B13248.78;35853 B13248.79;37800 B13248.80;40539 B13248.81;40819 B13248.82;35131 B13248.83;35573 B13248.84;36247 B13248.85;36577 B13248.86;41481 B13248.144;41810 B13248.88;42316 B13248.89;42755 B13248.90;41488 B13248.91;41817 B13248.92;42324 B13248.132;42763 B13248.94;42889 B13248.133;43060 B13248.96;43263 B13248.97;43361 B13248.98"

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
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11441 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1055573) 67108864, degreeTerms% "11441 1;11446 -1;19776 -1;20750 -1;21317 -1;21471 -1;29289 -1;30212 -1;34125 -1;34573 -1;29301 -1;30220 -1;34148 -1;34580 -1;37584 -1;37800 -1;40678 -1;40819 -1;35322 -1;35573 -1;36316 -1;36577 -1;41613 -1;41810 -1;42531 -1;42755 -1;41628 -1;41817 -1;42548 -1;42763 -1;43003 -1;43060 -1;43308 -1;43361 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11446 B13248.66;19776 B13248.99;20750 B13248.68;21317 B13248.100;21471 B13248.70;29289 B13248.101;30212 B13248.72;34125 B13248.102;34573 B13248.74;29301 B13248.103;30220 B13248.76;34148 B13248.104;34580 B13248.78;37584 B13248.135;37800 B13248.80;40678 B13248.136;40819 B13248.82;35322 B13248.107;35573 B13248.84;36316 B13248.108;36577 B13248.86;41613 B13248.137;41810 B13248.88;42531 B13248.138;42755 B13248.90;41628 B13248.139;41817 B13248.92;42548 B13248.140;42763 B13248.94;43003 B13248.113;43060 B13248.96;43308 B13248.114;43361 B13248.98"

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
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11441 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3388579) 67108864, degreeTerms% "11441 1;11445 -1;20968 -1;21253 -1;21317 -1;21471 -1;33280 -1;33806 -1;34125 -1;34573 -1;33288 -1;33814 -1;34148 -1;34580 -1;40449 -1;40539 -1;40678 -1;40819 -1;35933 -1;36247 -1;36316 -1;36577 -1;42191 -1;42316 -1;42531 -1;42755 -1;42205 -1;42324 -1;42548 -1;42763 -1;43187 -1;43263 -1;43308 -1;43361 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11445 B13248.66;20968 B13248.115;21253 B13248.69;21317 B13248.100;21471 B13248.70;33280 B13248.116;33806 B13248.73;34125 B13248.102;34573 B13248.74;33288 B13248.117;33814 B13248.77;34148 B13248.104;34580 B13248.78;40449 B13248.118;40539 B13248.81;40678 B13248.136;40819 B13248.82;35933 B13248.119;36247 B13248.85;36316 B13248.108;36577 B13248.86;42191 B13248.120;42316 B13248.89;42531 B13248.138;42755 B13248.90;42205 B13248.121;42324 B13248.132;42548 B13248.140;42763 B13248.94;43187 B13248.122;43263 B13248.97;43308 B13248.114;43361 B13248.98"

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
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11441 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3183349) 67108864, degreeTerms% "11441 1;11444 -1;26664 -1;28062 -1;29289 -1;30212 -1;33280 -1;33806 -1;34125 -1;34573 -1;33844 -1;35853 -1;37584 -1;37800 -1;40449 -1;40539 -1;40678 -1;40819 -1;39280 -1;41481 -1;41613 -1;41810 -1;42191 -1;42316 -1;42531 -1;42755 -1;42349 -1;42889 -1;43003 -1;43060 -1;43187 -1;43263 -1;43308 -1;43361 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11444 B13248.66;26664 B13248.124;28062 B13248.143;29289 B13248.101;30212 B13248.72;33280 B13248.116;33806 B13248.73;34125 B13248.102;34573 B13248.74;33844 B13248.125;35853 B13248.79;37584 B13248.135;37800 B13248.80;40449 B13248.118;40539 B13248.81;40678 B13248.136;40819 B13248.82;39280 B13248.126;41481 B13248.144;41613 B13248.137;41810 B13248.88;42191 B13248.120;42316 B13248.89;42531 B13248.138;42755 B13248.90;42349 B13248.127;42889 B13248.133;43003 B13248.113;43060 B13248.96;43187 B13248.122;43263 B13248.97;43308 B13248.114;43361 B13248.98"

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
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11441 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-695811) 16777216, degreeTerms% "11441 1;11443 -1;26714 -1;28069 -1;29301 -1;30220 -1;33288 -1;33814 -1;34148 -1;34580 -1;33844 -1;35853 -1;37584 -1;37800 -1;40449 -1;40539 -1;40678 -1;40819 -1;39343 -1;41488 -1;41628 -1;41817 -1;42205 -1;42324 -1;42548 -1;42763 -1;42349 -1;42889 -1;43003 -1;43060 -1;43187 -1;43263 -1;43308 -1;43361 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11443 B13248.66;26714 B13248.134;28069 B13248.75;29301 B13248.103;30220 B13248.76;33288 B13248.117;33814 B13248.77;34148 B13248.104;34580 B13248.78;33844 B13248.125;35853 B13248.79;37584 B13248.135;37800 B13248.80;40449 B13248.118;40539 B13248.81;40678 B13248.136;40819 B13248.82;39343 B13248.129;41488 B13248.91;41628 B13248.139;41817 B13248.92;42205 B13248.121;42324 B13248.132;42548 B13248.140;42763 B13248.94;42349 B13248.127;42889 B13248.133;43003 B13248.113;43060 B13248.96;43187 B13248.122;43263 B13248.97;43308 B13248.114;43361 B13248.98"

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
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11441 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2137227) 33554432, degreeTerms% "11441 1;11442 -1;34898 -1;35131 -1;35322 -1;35573 -1;35933 -1;36247 -1;36316 -1;36577 -1;39280 -1;41481 -1;41613 -1;41810 -1;42191 -1;42316 -1;42531 -1;42755 -1;39343 -1;41488 -1;41628 -1;41817 -1;42205 -1;42324 -1;42548 -1;42763 -1;42349 -1;42889 -1;43003 -1;43060 -1;43187 -1;43263 -1;43308 -1;43361 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11442 B13248.66;34898 B13248.128;35131 B13248.83;35322 B13248.107;35573 B13248.84;35933 B13248.119;36247 B13248.85;36316 B13248.108;36577 B13248.86;39280 B13248.126;41481 B13248.144;41613 B13248.137;41810 B13248.88;42191 B13248.120;42316 B13248.89;42531 B13248.138;42755 B13248.90;39343 B13248.129;41488 B13248.91;41628 B13248.139;41817 B13248.92;42205 B13248.121;42324 B13248.132;42548 B13248.140;42763 B13248.94;42349 B13248.127;42889 B13248.133;43003 B13248.113;43060 B13248.96;43187 B13248.122;43263 B13248.97;43308 B13248.114;43361 B13248.98"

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
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11448 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2120159) 67108864, degreeTerms% "11448 1;11454 -1;19330 -1;20751 -1;21254 -1;21472 -1;28064 -1;30214 -1;33808 -1;34575 -1;28067 -1;30218 -1;33812 -1;34579 -1;35855 -1;37802 -1;40540 -1;40820 -1;35132 -1;35574 -1;36248 -1;36578 -1;41482 -1;41811 -1;42317 -1;42756 -1;41487 -1;41816 -1;42323 -1;42762 -1;42891 -1;43061 -1;43264 -1;43362 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11454 B13248.66;19330 B13248.67;20751 B13248.68;21254 B13248.69;21472 B13248.70;28064 B13248.71;30214 B13248.72;33808 B13248.73;34575 B13248.74;28067 B13248.75;30218 B13248.76;33812 B13248.77;34579 B13248.78;35855 B13248.79;37802 B13248.80;40540 B13248.81;40820 B13248.82;35132 B13248.83;35574 B13248.84;36248 B13248.85;36578 B13248.86;41482 B13248.130;41811 B13248.88;42317 B13248.89;42756 B13248.90;41487 B13248.91;41816 B13248.92;42323 B13248.132;42762 B13248.94;42891 B13248.133;43061 B13248.96;43264 B13248.97;43362 B13248.98"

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
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11448 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1034527) 67108864, degreeTerms% "11448 1;11453 -1;19777 -1;20751 -1;21318 -1;21472 -1;29291 -1;30214 -1;34127 -1;34575 -1;29299 -1;30218 -1;34146 -1;34579 -1;37586 -1;37802 -1;40679 -1;40820 -1;35323 -1;35574 -1;36317 -1;36578 -1;41614 -1;41811 -1;42532 -1;42756 -1;41627 -1;41816 -1;42547 -1;42762 -1;43004 -1;43061 -1;43309 -1;43362 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11453 B13248.66;19777 B13248.99;20751 B13248.68;21318 B13248.100;21472 B13248.70;29291 B13248.101;30214 B13248.72;34127 B13248.102;34575 B13248.74;29299 B13248.103;30218 B13248.76;34146 B13248.104;34579 B13248.78;37586 B13248.135;37802 B13248.80;40679 B13248.136;40820 B13248.82;35323 B13248.107;35574 B13248.84;36317 B13248.108;36578 B13248.86;41614 B13248.137;41811 B13248.88;42532 B13248.138;42756 B13248.90;41627 B13248.139;41816 B13248.92;42547 B13248.140;42762 B13248.94;43004 B13248.113;43061 B13248.96;43309 B13248.114;43362 B13248.98"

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
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11448 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-690725) 16777216, degreeTerms% "11448 1;11452 -1;20969 -1;21254 -1;21318 -1;21472 -1;33282 -1;33808 -1;34127 -1;34575 -1;33286 -1;33812 -1;34146 -1;34579 -1;40450 -1;40540 -1;40679 -1;40820 -1;35934 -1;36248 -1;36317 -1;36578 -1;42192 -1;42317 -1;42532 -1;42756 -1;42204 -1;42323 -1;42547 -1;42762 -1;43188 -1;43264 -1;43309 -1;43362 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11452 B13248.66;20969 B13248.153;21254 B13248.69;21318 B13248.100;21472 B13248.70;33282 B13248.116;33808 B13248.73;34127 B13248.102;34575 B13248.74;33286 B13248.117;33812 B13248.77;34146 B13248.104;34579 B13248.78;40450 B13248.118;40540 B13248.81;40679 B13248.136;40820 B13248.82;35934 B13248.154;36248 B13248.85;36317 B13248.108;36578 B13248.86;42192 B13248.120;42317 B13248.89;42532 B13248.138;42756 B13248.90;42204 B13248.121;42323 B13248.132;42547 B13248.140;42762 B13248.94;43188 B13248.122;43264 B13248.97;43309 B13248.114;43362 B13248.98"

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
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11448 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-44925) 4194304, degreeTerms% "11448 1;11451 -1;26672 -1;28064 -1;29291 -1;30214 -1;33282 -1;33808 -1;34127 -1;34575 -1;33847 -1;35855 -1;37586 -1;37802 -1;40450 -1;40540 -1;40679 -1;40820 -1;39289 -1;41482 -1;41614 -1;41811 -1;42192 -1;42317 -1;42532 -1;42756 -1;42352 -1;42891 -1;43004 -1;43061 -1;43188 -1;43264 -1;43309 -1;43362 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11451 B13248.66;26672 B13248.124;28064 B13248.71;29291 B13248.101;30214 B13248.72;33282 B13248.116;33808 B13248.73;34127 B13248.102;34575 B13248.74;33847 B13248.125;35855 B13248.79;37586 B13248.135;37802 B13248.80;40450 B13248.118;40540 B13248.81;40679 B13248.136;40820 B13248.82;39289 B13248.126;41482 B13248.130;41614 B13248.137;41811 B13248.88;42192 B13248.120;42317 B13248.89;42532 B13248.138;42756 B13248.90;42352 B13248.127;42891 B13248.133;43004 B13248.113;43061 B13248.96;43188 B13248.122;43264 B13248.97;43309 B13248.114;43362 B13248.98"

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
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11448 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-708217) 67108864, degreeTerms% "11448 1;11450 -1;26679 -1;28067 -1;29299 -1;30218 -1;33286 -1;33812 -1;34146 -1;34579 -1;33847 -1;35855 -1;37586 -1;37802 -1;40450 -1;40540 -1;40679 -1;40820 -1;39298 -1;41487 -1;41627 -1;41816 -1;42204 -1;42323 -1;42547 -1;42762 -1;42352 -1;42891 -1;43004 -1;43061 -1;43188 -1;43264 -1;43309 -1;43362 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11450 B13248.66;26679 B13248.134;28067 B13248.75;29299 B13248.103;30218 B13248.76;33286 B13248.117;33812 B13248.77;34146 B13248.104;34579 B13248.78;33847 B13248.125;35855 B13248.79;37586 B13248.135;37802 B13248.80;40450 B13248.118;40540 B13248.81;40679 B13248.136;40820 B13248.82;39298 B13248.129;41487 B13248.91;41627 B13248.139;41816 B13248.92;42204 B13248.121;42323 B13248.132;42547 B13248.140;42762 B13248.94;42352 B13248.127;42891 B13248.133;43004 B13248.113;43061 B13248.96;43188 B13248.122;43264 B13248.97;43309 B13248.114;43362 B13248.98"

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
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11448 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-659739) 16777216, degreeTerms% "11448 1;11449 -1;34899 -1;35132 -1;35323 -1;35574 -1;35934 -1;36248 -1;36317 -1;36578 -1;39289 -1;41482 -1;41614 -1;41811 -1;42192 -1;42317 -1;42532 -1;42756 -1;39298 -1;41487 -1;41627 -1;41816 -1;42204 -1;42323 -1;42547 -1;42762 -1;42352 -1;42891 -1;43004 -1;43061 -1;43188 -1;43264 -1;43309 -1;43362 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11449 B13248.66;34899 B13248.128;35132 B13248.83;35323 B13248.107;35574 B13248.84;35934 B13248.154;36248 B13248.85;36317 B13248.108;36578 B13248.86;39289 B13248.126;41482 B13248.130;41614 B13248.137;41811 B13248.88;42192 B13248.120;42317 B13248.89;42532 B13248.138;42756 B13248.90;39298 B13248.129;41487 B13248.91;41627 B13248.139;41816 B13248.92;42204 B13248.121;42323 B13248.132;42547 B13248.140;42762 B13248.94;42352 B13248.127;42891 B13248.133;43004 B13248.113;43061 B13248.96;43188 B13248.122;43264 B13248.97;43309 B13248.114;43362 B13248.98"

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
  DegreeReuse.fromVerified 4 ⟨2015, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11455 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1672167) 67108864, degreeTerms% "11455 1;11460 -1;19331 -1;20752 -1;21256 -1;21473 -1;28070 -2;30226 -2;33816 -2;34582 -2;35862 -1;37807 -1;40541 -1;40821 -1;35125 -1;35566 -1;36240 -1;36569 -1;41483 -2;41818 -2;42318 -2;42764 -2;42892 -1;43062 -1;43265 -1;43363 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11460 B13248.66;19331 B13248.67;20752 B13248.68;21256 B13248.69;21473 B13248.70;28070 B13248.71;30226 B13248.72;33816 B13248.73;34582 B13248.74;28070 B13248.75;30226 B13248.76;33816 B13248.77;34582 B13248.78;35862 B13248.79;37807 B13248.80;40541 B13248.81;40821 B13248.82;35125 B13248.83;35566 B13248.84;36240 B13248.85;36569 B13248.86;41483 B13248.130;41818 B13248.88;42318 B13248.89;42764 B13248.90;41483 B13248.131;41818 B13248.92;42318 B13248.93;42764 B13248.94;42892 B13248.95;43062 B13248.96;43265 B13248.97;43363 B13248.98"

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

end EN.Certificate.ReplayDegreeRows.Rows13424
end
