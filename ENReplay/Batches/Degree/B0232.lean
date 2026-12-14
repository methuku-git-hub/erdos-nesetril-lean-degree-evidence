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
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskMoves.Rows14784
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P023
public import ENReplay.Keys.P038
public import ENReplay.Keys.P040
public import ENReplay.Keys.P043
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P058
public import ENReplay.Keys.P061
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
public import ENReplay.Keys.P071
public import ENReplay.Keys.P073
public import ENReplay.Keys.P039
public import ENReplay.Keys.P045
public import ENReplay.Keys.P052
public import ENReplay.Keys.P072
public import ENReplay.Keys.P074

@[expose] public section

/- ENReplay.Batches.Degree.B0232 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows14848

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12566 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-350603) 16777216, degreeTerms% "12566 1;12572 -1;22198 -1;23678 -1;25380 -1;32672 -1;28296 -1;32693 -1;32702 -1;38743 -1;28552 -1;33361 -1;35258 -1;39222 -1;38317 -1;39246 -1;43941 -1;44208 -1;32155 -1;43857 -1;35274 -1;43965 -1;38338 -1;43970 -1;39252 -1;44227 -1;40954 -1;45122 -1;41546 -1;45241 -1;45169 -1;45252 -1;45259 -1;45292 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12572 B14784.115;22198 B14784.67;23678 B14784.68;25380 B14784.69;32672 B14784.70;28296 B14784.71;32693 B14784.72;32702 B14784.73;38743 B14784.74;28552 B14784.75;33361 B14784.76;35258 B14784.77;39222 B14784.78;38317 B14784.79;39246 B14784.80;43941 B14784.81;44208 B14784.82;32155 B14784.83;43857 B14784.84;35274 B14784.85;43965 B14784.86;38338 B14784.87;43970 B14784.88;39252 B14784.89;44227 B14784.90;40954 B14784.145;45122 B14784.92;41546 B14784.93;45241 B14784.94;45169 B14784.95;45252 B14784.96;45259 B14784.97;45292 B14784.98"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12566 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-235761) 8388608, degreeTerms% "12566 1;12571 -1;22216 -1;23678 -1;28310 -1;32672 -1;25390 -1;32693 -1;32707 -1;38743 -1;28585 -1;33361 -1;38332 -1;39222 -1;35291 -1;39246 -1;43954 -1;44208 -1;32189 -1;43857 -1;38350 -1;43965 -1;35288 -1;43970 -1;39266 -1;44227 -1;40990 -1;45122 -1;45162 -1;45241 -1;41586 -1;45252 -1;45261 -1;45292 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12571 B14784.115;22216 B14784.130;23678 B14784.68;28310 B14784.100;32672 B14784.70;25390 B14784.131;32693 B14784.72;32707 B14784.102;38743 B14784.74;28585 B14784.117;33361 B14784.76;38332 B14784.104;39222 B14784.78;35291 B14784.119;39246 B14784.80;43954 B14784.106;44208 B14784.82;32189 B14784.125;43857 B14784.84;38350 B14784.108;43965 B14784.86;35288 B14784.127;43970 B14784.88;39266 B14784.110;44227 B14784.90;40990 B14784.121;45122 B14784.92;45162 B14784.112;45241 B14784.94;41586 B14784.148;45252 B14784.96;45261 B14784.114;45292 B14784.98"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12566 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1672483) 67108864, degreeTerms% "12566 1;12570 -1;22223 -1;25380 -1;28310 -1;32672 -1;23687 -1;32702 -1;32707 -1;38743 -1;32204 -1;35258 -1;38332 -1;39222 -1;43848 -1;43941 -1;43954 -1;44208 -1;28567 -1;35274 -1;38350 -1;43965 -1;33367 -1;39252 -1;39266 -1;44227 -1;40976 -1;41546 -1;45162 -1;45241 -1;45126 -1;45259 -1;45261 -1;45292 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12570 B14784.115;22223 B14784.99;25380 B14784.69;28310 B14784.100;32672 B14784.70;23687 B14784.101;32702 B14784.73;32707 B14784.102;38743 B14784.74;32204 B14784.103;35258 B14784.77;38332 B14784.104;39222 B14784.78;43848 B14784.105;43941 B14784.81;43954 B14784.106;44208 B14784.82;28567 B14784.107;35274 B14784.85;38350 B14784.108;43965 B14784.86;33367 B14784.109;39252 B14784.89;39266 B14784.110;44227 B14784.90;40976 B14784.111;41546 B14784.93;45162 B14784.112;45241 B14784.94;45126 B14784.143;45259 B14784.97;45261 B14784.114;45292 B14784.98"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12566 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1030627) 67108864, degreeTerms% "12566 1;12569 -1;22225 -1;28296 -1;25390 -1;32693 -1;23687 -1;32702 -1;32707 -1;38743 -1;32209 -1;38317 -1;35291 -1;39246 -1;43848 -1;43941 -1;43954 -1;44208 -1;28573 -1;38338 -1;35288 -1;43970 -1;33367 -1;39252 -1;39266 -1;44227 -1;40986 -1;45169 -1;41586 -1;45252 -1;45126 -1;45259 -1;45261 -1;45292 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12569 B14784.115;22225 B14784.135;28296 B14784.71;25390 B14784.131;32693 B14784.72;23687 B14784.101;32702 B14784.73;32707 B14784.102;38743 B14784.74;32209 B14784.118;38317 B14784.79;35291 B14784.119;39246 B14784.80;43848 B14784.105;43941 B14784.81;43954 B14784.106;44208 B14784.82;28573 B14784.126;38338 B14784.87;35288 B14784.127;43970 B14784.88;33367 B14784.109;39252 B14784.89;39266 B14784.110;44227 B14784.90;40986 B14784.142;45169 B14784.95;41586 B14784.148;45252 B14784.96;45126 B14784.143;45259 B14784.97;45261 B14784.114;45292 B14784.98"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12566 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-498129) 33554432, degreeTerms% "12566 1;12568 -1;25861 -1;28552 -1;28585 -1;33361 -1;32204 -1;35258 -1;38332 -1;39222 -1;32209 -1;38317 -1;35291 -1;39246 -1;43848 -1;43941 -1;43954 -1;44208 -1;37205 -1;40954 -1;40990 -1;45122 -1;40976 -1;41546 -1;45162 -1;45241 -1;40986 -1;45169 -1;41586 -1;45252 -1;45126 -1;45259 -1;45261 -1;45292 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12568 B14784.115;25861 B14784.116;28552 B14784.75;28585 B14784.117;33361 B14784.76;32204 B14784.103;35258 B14784.77;38332 B14784.104;39222 B14784.78;32209 B14784.118;38317 B14784.79;35291 B14784.119;39246 B14784.80;43848 B14784.105;43941 B14784.81;43954 B14784.106;44208 B14784.82;37205 B14784.138;40954 B14784.145;40990 B14784.121;45122 B14784.92;40976 B14784.111;41546 B14784.93;45162 B14784.112;45241 B14784.94;40986 B14784.142;45169 B14784.95;41586 B14784.148;45252 B14784.96;45126 B14784.143;45259 B14784.97;45261 B14784.114;45292 B14784.98"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12566 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-387125) 16777216, degreeTerms% "12566 1;12567 -1;25838 -1;32155 -1;32189 -1;43857 -1;28567 -1;35274 -1;38350 -1;43965 -1;28573 -1;38338 -1;35288 -1;43970 -1;33367 -1;39252 -1;39266 -1;44227 -1;37205 -1;40954 -1;40990 -1;45122 -1;40976 -1;41546 -1;45162 -1;45241 -1;40986 -1;45169 -1;41586 -1;45252 -1;45126 -1;45259 -1;45261 -1;45292 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12567 B14784.115;25838 B14784.124;32155 B14784.83;32189 B14784.125;43857 B14784.84;28567 B14784.107;35274 B14784.85;38350 B14784.108;43965 B14784.86;28573 B14784.126;38338 B14784.87;35288 B14784.127;43970 B14784.88;33367 B14784.109;39252 B14784.89;39266 B14784.110;44227 B14784.90;37205 B14784.138;40954 B14784.145;40990 B14784.121;45122 B14784.92;40976 B14784.111;41546 B14784.93;45162 B14784.112;45241 B14784.94;40986 B14784.142;45169 B14784.95;41586 B14784.148;45252 B14784.96;45126 B14784.143;45259 B14784.97;45261 B14784.114;45292 B14784.98"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12573 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1557185) 67108864, degreeTerms% "12573 1;12577 -1;22201 -1;23680 -1;25384 -1;32675 -2;28301 -1;32704 -1;38744 -1;28558 -1;33362 -1;35264 -1;39225 -2;38319 -1;43943 -1;44209 -1;32159 -1;43859 -1;35277 -1;43967 -2;38341 -1;39256 -1;44228 -1;40960 -1;45123 -1;41557 -1;45243 -2;45164 -1;45260 -1;45293 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12577 B14784.66;22201 B14784.67;23680 B14784.68;25384 B14784.69;32675 B14784.70;28301 B14784.71;32675 B14784.72;32704 B14784.73;38744 B14784.74;28558 B14784.75;33362 B14784.76;35264 B14784.77;39225 B14784.78;38319 B14784.79;39225 B14784.80;43943 B14784.81;44209 B14784.82;32159 B14784.83;43859 B14784.84;35277 B14784.85;43967 B14784.86;38341 B14784.87;43967 B14784.88;39256 B14784.89;44228 B14784.90;40960 B14784.91;45123 B14784.92;41557 B14784.93;45243 B14784.94;45164 B14784.95;45243 B14784.96;45260 B14784.97;45293 B14784.98"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12573 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1557185) 67108864, degreeTerms% "12573 1;12577 -1;22201 -1;23680 -1;28301 -1;32675 -2;25384 -1;32704 -1;38744 -1;28558 -1;33362 -1;38319 -1;39225 -2;35264 -1;43943 -1;44209 -1;32159 -1;43859 -1;38341 -1;43967 -2;35277 -1;39256 -1;44228 -1;40960 -1;45123 -1;45164 -1;45243 -2;41557 -1;45260 -1;45293 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12577 B14784.66;22201 B14784.67;23680 B14784.68;25384 B14784.69;32675 B14784.70;28301 B14784.71;32675 B14784.72;32704 B14784.73;38744 B14784.74;28558 B14784.75;33362 B14784.76;35264 B14784.77;39225 B14784.78;38319 B14784.79;39225 B14784.80;43943 B14784.81;44209 B14784.82;32159 B14784.83;43859 B14784.84;35277 B14784.85;43967 B14784.86;38341 B14784.87;43967 B14784.88;39256 B14784.89;44228 B14784.90;40960 B14784.91;45123 B14784.92;41557 B14784.93;45243 B14784.94;45164 B14784.95;45243 B14784.96;45260 B14784.97;45293 B14784.98"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12573 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2161867) 67108864, degreeTerms% "12573 1;12576 -1;22224 -1;25384 -1;28301 -1;32675 -1;23688 -1;32704 -2;38744 -1;32206 -1;35264 -1;38319 -1;39225 -1;43849 -1;43943 -2;44209 -1;28568 -1;35277 -1;38341 -1;43967 -1;33368 -1;39256 -2;44228 -1;40978 -1;41557 -1;45164 -1;45243 -1;45127 -1;45260 -2;45293 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12576 B14784.66;22224 B14784.99;25384 B14784.69;28301 B14784.100;32675 B14784.70;23688 B14784.101;32704 B14784.73;32704 B14784.102;38744 B14784.74;32206 B14784.103;35264 B14784.77;38319 B14784.104;39225 B14784.78;43849 B14784.105;43943 B14784.81;43943 B14784.106;44209 B14784.82;28568 B14784.107;35277 B14784.85;38341 B14784.108;43967 B14784.86;33368 B14784.109;39256 B14784.89;39256 B14784.110;44228 B14784.90;40978 B14784.141;41557 B14784.93;45164 B14784.112;45243 B14784.94;45127 B14784.143;45260 B14784.97;45260 B14784.114;45293 B14784.98"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12573 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2161867) 67108864, degreeTerms% "12573 1;12576 -1;22224 -1;28301 -1;25384 -1;32675 -1;23688 -1;32704 -2;38744 -1;32206 -1;38319 -1;35264 -1;39225 -1;43849 -1;43943 -2;44209 -1;28568 -1;38341 -1;35277 -1;43967 -1;33368 -1;39256 -2;44228 -1;40978 -1;45164 -1;41557 -1;45243 -1;45127 -1;45260 -2;45293 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12576 B14784.66;22224 B14784.99;25384 B14784.69;28301 B14784.100;32675 B14784.70;23688 B14784.101;32704 B14784.73;32704 B14784.102;38744 B14784.74;32206 B14784.103;35264 B14784.77;38319 B14784.104;39225 B14784.78;43849 B14784.105;43943 B14784.81;43943 B14784.106;44209 B14784.82;28568 B14784.107;35277 B14784.85;38341 B14784.108;43967 B14784.86;33368 B14784.109;39256 B14784.89;39256 B14784.110;44228 B14784.90;40978 B14784.141;41557 B14784.93;45164 B14784.112;45243 B14784.94;45127 B14784.143;45260 B14784.97;45260 B14784.114;45293 B14784.98"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12573 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-6870125) 67108864, degreeTerms% "12573 1;12575 -1;25862 -1;28558 -2;33362 -1;32206 -2;35264 -2;38319 -2;39225 -2;43849 -1;43943 -2;44209 -1;37206 -1;40960 -2;45123 -1;40978 -2;41557 -2;45164 -2;45243 -2;45127 -1;45260 -2;45293 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12575 B14784.115;25862 B14784.116;28558 B14784.75;28558 B14784.117;33362 B14784.76;32206 B14784.103;35264 B14784.77;38319 B14784.104;39225 B14784.78;32206 B14784.118;38319 B14784.79;35264 B14784.119;39225 B14784.80;43849 B14784.105;43943 B14784.81;43943 B14784.106;44209 B14784.82;37206 B14784.138;40960 B14784.91;40960 B14784.121;45123 B14784.92;40978 B14784.141;41557 B14784.93;45164 B14784.112;45243 B14784.94;40978 B14784.142;45164 B14784.95;41557 B14784.123;45243 B14784.96;45127 B14784.143;45260 B14784.97;45260 B14784.114;45293 B14784.98"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12573 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-56477) 2097152, degreeTerms% "12573 1;12574 -1;25839 -1;32159 -2;43859 -1;28568 -2;35277 -2;38341 -2;43967 -2;33368 -1;39256 -2;44228 -1;37206 -1;40960 -2;45123 -1;40978 -2;41557 -2;45164 -2;45243 -2;45127 -1;45260 -2;45293 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12574 B14784.115;25839 B14784.124;32159 B14784.83;32159 B14784.125;43859 B14784.84;28568 B14784.107;35277 B14784.85;38341 B14784.108;43967 B14784.86;28568 B14784.126;38341 B14784.87;35277 B14784.127;43967 B14784.88;33368 B14784.109;39256 B14784.89;39256 B14784.110;44228 B14784.90;37206 B14784.138;40960 B14784.91;40960 B14784.121;45123 B14784.92;40978 B14784.141;41557 B14784.93;45164 B14784.112;45243 B14784.94;40978 B14784.142;45164 B14784.95;41557 B14784.123;45243 B14784.96;45127 B14784.143;45260 B14784.97;45260 B14784.114;45293 B14784.98"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12578 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1269389) 67108864, degreeTerms% "12578 1;12581 -1;22203 -1;23683 -1;25382 -1;32677 -2;28302 -1;32697 -1;38745 -1;28554 -1;33363 -1;35260 -2;39226 -2;38323 -1;39251 -1;43945 -2;44214 -2;32162 -1;43851 -1;38333 -1;43958 -1;40957 -1;45124 -1;41550 -1;45245 -2;45165 -1;45255 -1;45294 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12581 B14784.140;22203 B14784.67;23683 B14784.68;25382 B14784.69;32677 B14784.70;28302 B14784.71;32697 B14784.72;32677 B14784.73;38745 B14784.74;28554 B14784.75;33363 B14784.76;35260 B14784.77;39226 B14784.78;38323 B14784.79;39251 B14784.80;43945 B14784.81;44214 B14784.82;32162 B14784.83;43851 B14784.84;35260 B14784.85;43945 B14784.86;38333 B14784.87;43958 B14784.88;39226 B14784.89;44214 B14784.90;40957 B14784.145;45124 B14784.92;41550 B14784.93;45245 B14784.94;45165 B14784.151;45255 B14784.96;45245 B14784.97;45294 B14784.98"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12578 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2394405) 67108864, degreeTerms% "12578 1;12580 -1;22219 -1;23683 -1;28302 -1;32677 -1;25391 -1;32697 -2;38745 -1;28576 -1;33363 -1;38333 -1;39226 -1;35290 -2;39251 -2;43958 -2;44214 -2;32194 -1;43851 -1;38323 -1;43945 -1;40988 -1;45124 -1;45165 -1;45245 -1;41587 -1;45255 -2;45294 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12580 B14784.140;22219 B14784.130;23683 B14784.68;28302 B14784.152;32677 B14784.70;25391 B14784.131;32697 B14784.72;32697 B14784.102;38745 B14784.74;28576 B14784.117;33363 B14784.76;38333 B14784.104;39226 B14784.78;35290 B14784.119;39251 B14784.80;43958 B14784.106;44214 B14784.82;32194 B14784.125;43851 B14784.84;38323 B14784.108;43945 B14784.86;35290 B14784.127;43958 B14784.88;39251 B14784.110;44214 B14784.90;40988 B14784.121;45124 B14784.92;45165 B14784.112;45245 B14784.94;41587 B14784.123;45255 B14784.96;45255 B14784.114;45294 B14784.98"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12578 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1269389) 67108864, degreeTerms% "12578 1;12581 -1;22203 -1;25382 -1;28302 -1;32677 -2;23683 -1;32697 -1;38745 -1;32162 -1;35260 -2;38333 -1;39226 -2;43851 -1;43945 -2;43958 -1;44214 -2;28554 -1;38323 -1;33363 -1;39251 -1;40957 -1;41550 -1;45165 -1;45245 -2;45124 -1;45255 -1;45294 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12581 B14784.140;22203 B14784.67;23683 B14784.68;25382 B14784.69;32677 B14784.70;28302 B14784.71;32697 B14784.72;32677 B14784.73;38745 B14784.74;28554 B14784.75;33363 B14784.76;35260 B14784.77;39226 B14784.78;38323 B14784.79;39251 B14784.80;43945 B14784.81;44214 B14784.82;32162 B14784.83;43851 B14784.84;35260 B14784.85;43945 B14784.86;38333 B14784.87;43958 B14784.88;39226 B14784.89;44214 B14784.90;40957 B14784.145;45124 B14784.92;41550 B14784.93;45245 B14784.94;45165 B14784.151;45255 B14784.96;45245 B14784.97;45294 B14784.98"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12578 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2394405) 67108864, degreeTerms% "12578 1;12580 -1;22219 -1;28302 -1;25391 -1;32697 -2;23683 -1;32677 -1;38745 -1;32194 -1;38323 -1;35290 -2;39251 -2;43851 -1;43945 -1;43958 -2;44214 -2;28576 -1;38333 -1;33363 -1;39226 -1;40988 -1;45165 -1;41587 -1;45255 -2;45124 -1;45245 -1;45294 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12580 B14784.140;22219 B14784.130;23683 B14784.68;28302 B14784.152;32677 B14784.70;25391 B14784.131;32697 B14784.72;32697 B14784.102;38745 B14784.74;28576 B14784.117;33363 B14784.76;38333 B14784.104;39226 B14784.78;35290 B14784.119;39251 B14784.80;43958 B14784.106;44214 B14784.82;32194 B14784.125;43851 B14784.84;38323 B14784.108;43945 B14784.86;35290 B14784.127;43958 B14784.88;39251 B14784.110;44214 B14784.90;40988 B14784.121;45124 B14784.92;45165 B14784.112;45245 B14784.94;41587 B14784.123;45255 B14784.96;45255 B14784.114;45294 B14784.98"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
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

end EN.Certificate.ReplayDegreeRows.Rows14848
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14864

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12578 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-327197) 33554432, degreeTerms% "12578 1;12579 -1;25843 -1;28554 -1;28576 -1;33363 -1;32162 -1;35260 -1;38333 -1;39226 -1;32194 -1;38323 -1;35290 -1;39251 -1;43851 -1;43945 -1;43958 -1;44214 -1;37208 -1;40957 -2;40988 -2;45124 -2;41550 -1;45165 -2;45245 -2;41587 -1;45255 -2;45294 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12579 B14784.140;25843 B14784.116;28554 B14784.75;28576 B14784.117;33363 B14784.76;32162 B14784.103;35260 B14784.77;38333 B14784.104;39226 B14784.78;32194 B14784.118;38323 B14784.79;35290 B14784.119;39251 B14784.80;43851 B14784.105;43945 B14784.81;43958 B14784.106;44214 B14784.82;37208 B14784.120;40957 B14784.145;40988 B14784.121;45124 B14784.92;40957 B14784.111;41550 B14784.93;45165 B14784.112;45245 B14784.94;40988 B14784.142;45165 B14784.151;41587 B14784.123;45255 B14784.96;45124 B14784.143;45245 B14784.97;45255 B14784.114;45294 B14784.98"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12578 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-327197) 33554432, degreeTerms% "12578 1;12579 -1;25843 -1;32162 -1;32194 -1;43851 -1;28554 -1;35260 -1;38323 -1;43945 -1;28576 -1;38333 -1;35290 -1;43958 -1;33363 -1;39226 -1;39251 -1;44214 -1;37208 -1;40957 -2;40988 -2;45124 -2;41550 -1;45165 -2;45245 -2;41587 -1;45255 -2;45294 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12579 B14784.140;25843 B14784.116;28554 B14784.75;28576 B14784.117;33363 B14784.76;32162 B14784.103;35260 B14784.77;38333 B14784.104;39226 B14784.78;32194 B14784.118;38323 B14784.79;35290 B14784.119;39251 B14784.80;43851 B14784.105;43945 B14784.81;43958 B14784.106;44214 B14784.82;37208 B14784.120;40957 B14784.145;40988 B14784.121;45124 B14784.92;40957 B14784.111;41550 B14784.93;45165 B14784.112;45245 B14784.94;40988 B14784.142;45165 B14784.151;41587 B14784.123;45255 B14784.96;45124 B14784.143;45245 B14784.97;45255 B14784.114;45294 B14784.98"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12582 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1621851) 67108864, degreeTerms% "12582 1;12584 -1;22204 -1;23684 -1;25385 -1;32679 -1;28298 -1;32695 -2;38746 -1;28555 -1;33364 -1;35263 -1;39230 -1;38320 -2;39247 -2;43947 -2;44215 -2;32164 -1;43852 -1;35278 -1;43956 -1;40959 -1;45125 -1;41555 -1;45246 -1;45170 -1;45254 -2;45295 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12584 B14784.139;22204 B14784.67;23684 B14784.68;25385 B14784.69;32679 B14784.70;28298 B14784.71;32695 B14784.72;32695 B14784.73;38746 B14784.74;28555 B14784.75;33364 B14784.76;35263 B14784.77;39230 B14784.78;38320 B14784.79;39247 B14784.80;43947 B14784.81;44215 B14784.82;32164 B14784.83;43852 B14784.128;35278 B14784.85;43956 B14784.86;38320 B14784.87;43947 B14784.88;39247 B14784.89;44215 B14784.129;40959 B14784.91;45125 B14784.92;41555 B14784.93;45246 B14784.94;45170 B14784.95;45254 B14784.96;45254 B14784.97;45295 B14784.98"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12582 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-168795) 67108864, degreeTerms% "12582 1;12585 -1;22218 -1;23684 -1;28311 -1;32679 -2;25385 -1;32695 -1;38746 -1;28571 -1;33364 -1;38336 -2;39230 -2;35278 -1;39247 -1;43956 -2;44215 -2;32192 -1;43852 -1;35263 -1;43947 -1;40979 -1;45125 -1;45166 -1;45246 -2;41555 -1;45254 -1;45295 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12585 B14784.139;22218 B14784.130;23684 B14784.68;28311 B14784.100;32679 B14784.70;25385 B14784.146;32695 B14784.72;32679 B14784.102;38746 B14784.74;28571 B14784.117;33364 B14784.76;38336 B14784.104;39230 B14784.78;35278 B14784.119;39247 B14784.80;43956 B14784.106;44215 B14784.82;32192 B14784.125;43852 B14784.128;38336 B14784.108;43956 B14784.86;35263 B14784.127;43947 B14784.88;39230 B14784.110;44215 B14784.129;40979 B14784.121;45125 B14784.92;45166 B14784.112;45246 B14784.94;41555 B14784.148;45254 B14784.96;45246 B14784.114;45295 B14784.98"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12582 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-168795) 67108864, degreeTerms% "12582 1;12585 -1;22218 -1;25385 -1;28311 -1;32679 -2;23684 -1;32695 -1;38746 -1;32192 -1;35263 -1;38336 -2;39230 -2;43852 -1;43947 -1;43956 -2;44215 -2;28571 -1;35278 -1;33364 -1;39247 -1;40979 -1;41555 -1;45166 -1;45246 -2;45125 -1;45254 -1;45295 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12585 B14784.139;22218 B14784.130;23684 B14784.68;28311 B14784.100;32679 B14784.70;25385 B14784.146;32695 B14784.72;32679 B14784.102;38746 B14784.74;28571 B14784.117;33364 B14784.76;38336 B14784.104;39230 B14784.78;35278 B14784.119;39247 B14784.80;43956 B14784.106;44215 B14784.82;32192 B14784.125;43852 B14784.128;38336 B14784.108;43956 B14784.86;35263 B14784.127;43947 B14784.88;39230 B14784.110;44215 B14784.129;40979 B14784.121;45125 B14784.92;45166 B14784.112;45246 B14784.94;41555 B14784.148;45254 B14784.96;45246 B14784.114;45295 B14784.98"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12582 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1621851) 67108864, degreeTerms% "12582 1;12584 -1;22204 -1;28298 -1;25385 -1;32695 -2;23684 -1;32679 -1;38746 -1;32164 -1;38320 -2;35278 -1;39247 -2;43852 -1;43947 -2;43956 -1;44215 -2;28555 -1;35263 -1;33364 -1;39230 -1;40959 -1;45170 -1;41555 -1;45254 -2;45125 -1;45246 -1;45295 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12584 B14784.139;22204 B14784.67;23684 B14784.68;25385 B14784.69;32679 B14784.70;28298 B14784.71;32695 B14784.72;32695 B14784.73;38746 B14784.74;28555 B14784.75;33364 B14784.76;35263 B14784.77;39230 B14784.78;38320 B14784.79;39247 B14784.80;43947 B14784.81;44215 B14784.82;32164 B14784.83;43852 B14784.128;35278 B14784.85;43956 B14784.86;38320 B14784.87;43947 B14784.88;39247 B14784.89;44215 B14784.129;40959 B14784.91;45125 B14784.92;41555 B14784.93;45246 B14784.94;45170 B14784.95;45254 B14784.96;45254 B14784.97;45295 B14784.98"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12582 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (63889) 16777216, degreeTerms% "12582 1;12583 -1;25845 -1;28555 -1;28571 -1;33364 -1;32192 -1;35263 -1;38336 -1;39230 -1;32164 -1;38320 -1;35278 -1;39247 -1;43852 -1;43947 -1;43956 -1;44215 -1;37209 -1;40959 -2;40979 -2;45125 -2;41555 -2;45166 -1;45246 -2;45170 -1;45254 -2;45295 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12583 B14784.139;25845 B14784.153;28555 B14784.75;28571 B14784.117;33364 B14784.76;32192 B14784.103;35263 B14784.77;38336 B14784.104;39230 B14784.78;32164 B14784.118;38320 B14784.79;35278 B14784.119;39247 B14784.80;43852 B14784.105;43947 B14784.81;43956 B14784.106;44215 B14784.82;37209 B14784.154;40959 B14784.91;40979 B14784.121;45125 B14784.92;40979 B14784.141;41555 B14784.93;45166 B14784.112;45246 B14784.94;40959 B14784.142;45170 B14784.95;41555 B14784.148;45254 B14784.96;45125 B14784.149;45254 B14784.97;45246 B14784.114;45295 B14784.98"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12582 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (63889) 16777216, degreeTerms% "12582 1;12583 -1;25845 -1;32164 -1;32192 -1;43852 -1;28571 -1;35278 -1;38336 -1;43956 -1;28555 -1;38320 -1;35263 -1;43947 -1;33364 -1;39247 -1;39230 -1;44215 -1;37209 -1;40959 -2;40979 -2;45125 -2;41555 -2;45166 -1;45246 -2;45170 -1;45254 -2;45295 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12583 B14784.139;25845 B14784.153;28555 B14784.75;28571 B14784.117;33364 B14784.76;32192 B14784.103;35263 B14784.77;38336 B14784.104;39230 B14784.78;32164 B14784.118;38320 B14784.79;35278 B14784.119;39247 B14784.80;43852 B14784.105;43947 B14784.81;43956 B14784.106;44215 B14784.82;37209 B14784.154;40959 B14784.91;40979 B14784.121;45125 B14784.92;40979 B14784.141;41555 B14784.93;45166 B14784.112;45246 B14784.94;40959 B14784.142;45170 B14784.95;41555 B14784.148;45254 B14784.96;45125 B14784.149;45254 B14784.97;45246 B14784.114;45295 B14784.98"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12586 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-782215) 67108864, degreeTerms% "12586 1;12592 -1;22271 -1;23728 -1;25398 -1;32774 -1;28378 -1;33227 -1;32842 -1;38747 -1;28775 -1;33584 -1;35301 -1;39345 -1;38532 -1;40411 -1;43972 -1;44229 -1;32295 -1;43908 -1;35334 -1;44020 -1;38869 -1;44216 -1;39430 -1;44285 -1;41025 -1;45184 -1;41617 -1;45356 -1;45343 -1;45516 -1;45403 -1;45600 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12592 B14784.155;22271 B14784.156;23728 B14784.157;25398 B14784.158;32774 B14784.159;28378 B14784.160;33227 B14784.161;32842 B14784.162;38747 B14784.163;28775 B14784.164;33584 B14784.165;35301 B14784.166;39345 B14784.167;38532 B14784.168;40411 B14784.169;43972 B14784.170;44229 B14784.171;32295 B14784.172;43908 B14784.173;35334 B14784.174;44020 B14784.175;38869 B14784.176;44216 B14784.177;39430 B14784.178;44285 B14784.179;41025 B14784.180;45184 B14784.181;41617 B14784.182;45356 B14784.183;45343 B14784.184;45516 B14784.185;45403 B14784.186;45600 B14784.187"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12586 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-851979) 67108864, degreeTerms% "12586 1;12591 -1;22754 -1;23728 -1;28412 -1;32774 -1;29003 -1;33227 -1;33295 -1;38747 -1;31407 -1;33584 -1;38832 -1;39345 -1;39189 -1;40411 -1;44178 -1;44229 -1;38162 -1;43908 -1;38600 -1;44020 -1;39257 -1;44216 -1;40460 -1;44285 -1;45128 -1;45184 -1;45296 -1;45356 -1;45431 -1;45516 -1;45555 -1;45600 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12591 B14784.155;22754 B14784.188;23728 B14784.157;28412 B14784.189;32774 B14784.159;29003 B14784.190;33227 B14784.161;33295 B14784.191;38747 B14784.163;31407 B14784.192;33584 B14784.165;38832 B14784.193;39345 B14784.167;39189 B14784.194;40411 B14784.169;44178 B14784.195;44229 B14784.171;38162 B14784.196;43908 B14784.173;38600 B14784.197;44020 B14784.175;39257 B14784.198;44216 B14784.177;40460 B14784.199;44285 B14784.179;45128 B14784.200;45184 B14784.181;45296 B14784.201;45356 B14784.183;45431 B14784.202;45516 B14784.185;45555 B14784.203;45600 B14784.187"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12586 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-229953) 16777216, degreeTerms% "12586 1;12590 -1;22320 -1;25398 -1;28412 -1;32774 -1;23770 -1;32842 -1;33295 -1;38747 -1;32321 -1;35301 -1;38832 -1;39345 -1;43863 -1;43972 -1;44178 -1;44229 -1;28840 -1;35334 -1;38600 -1;44020 -1;33661 -1;39430 -1;40460 -1;44285 -1;41055 -1;41617 -1;45296 -1;45356 -1;45259 -1;45403 -1;45555 -1;45600 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12590 B14784.155;22320 B14784.204;25398 B14784.158;28412 B14784.189;32774 B14784.159;23770 B14784.205;32842 B14784.162;33295 B14784.191;38747 B14784.163;32321 B14784.206;35301 B14784.166;38832 B14784.193;39345 B14784.167;43863 B14784.207;43972 B14784.170;44178 B14784.195;44229 B14784.171;28840 B14784.208;35334 B14784.174;38600 B14784.197;44020 B14784.175;33661 B14784.209;39430 B14784.178;40460 B14784.199;44285 B14784.179;41055 B14784.210;41617 B14784.182;45296 B14784.201;45356 B14784.183;45259 B14784.211;45403 B14784.186;45555 B14784.203;45600 B14784.187"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12586 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-383107) 33554432, degreeTerms% "12586 1;12589 -1;22803 -1;28378 -1;29003 -1;33227 -1;23770 -1;32842 -1;33295 -1;38747 -1;38146 -1;38532 -1;39189 -1;40411 -1;43863 -1;43972 -1;44178 -1;44229 -1;31472 -1;38869 -1;39257 -1;44216 -1;33661 -1;39430 -1;40460 -1;44285 -1;45169 -1;45343 -1;45431 -1;45516 -1;45259 -1;45403 -1;45555 -1;45600 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12589 B14784.155;22803 B14784.212;28378 B14784.160;29003 B14784.190;33227 B14784.161;23770 B14784.205;32842 B14784.162;33295 B14784.191;38747 B14784.163;38146 B14784.213;38532 B14784.168;39189 B14784.194;40411 B14784.169;43863 B14784.207;43972 B14784.170;44178 B14784.195;44229 B14784.171;31472 B14784.214;38869 B14784.176;39257 B14784.198;44216 B14784.177;33661 B14784.209;39430 B14784.178;40460 B14784.199;44285 B14784.179;45169 B14784.215;45343 B14784.184;45431 B14784.202;45516 B14784.185;45259 B14784.211;45403 B14784.186;45555 B14784.203;45600 B14784.187"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12586 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-12721) 1048576, degreeTerms% "12586 1;12588 -1;26745 -1;28775 -1;31407 -1;33584 -1;32321 -1;35301 -1;38832 -1;39345 -1;38146 -1;38532 -1;39189 -1;40411 -1;43863 -1;43972 -1;44178 -1;44229 -1;38905 -1;41025 -1;45128 -1;45184 -1;41055 -1;41617 -1;45296 -1;45356 -1;45169 -1;45343 -1;45431 -1;45516 -1;45259 -1;45403 -1;45555 -1;45600 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12588 B14784.155;26745 B14784.216;28775 B14784.164;31407 B14784.192;33584 B14784.165;32321 B14784.206;35301 B14784.166;38832 B14784.193;39345 B14784.167;38146 B14784.213;38532 B14784.168;39189 B14784.194;40411 B14784.169;43863 B14784.207;43972 B14784.170;44178 B14784.195;44229 B14784.171;38905 B14784.217;41025 B14784.180;45128 B14784.200;45184 B14784.181;41055 B14784.210;41617 B14784.182;45296 B14784.201;45356 B14784.183;45169 B14784.215;45343 B14784.184;45431 B14784.202;45516 B14784.185;45259 B14784.211;45403 B14784.186;45555 B14784.203;45600 B14784.187"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12586 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-84125) 8388608, degreeTerms% "12586 1;12587 -1;26772 -1;32295 -1;38162 -1;43908 -1;28840 -1;35334 -1;38600 -1;44020 -1;31472 -1;38869 -1;39257 -1;44216 -1;33661 -1;39430 -1;40460 -1;44285 -1;38905 -1;41025 -1;45128 -1;45184 -1;41055 -1;41617 -1;45296 -1;45356 -1;45169 -1;45343 -1;45431 -1;45516 -1;45259 -1;45403 -1;45555 -1;45600 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12587 B14784.155;26772 B14784.218;32295 B14784.172;38162 B14784.196;43908 B14784.173;28840 B14784.208;35334 B14784.174;38600 B14784.197;44020 B14784.175;31472 B14784.214;38869 B14784.176;39257 B14784.198;44216 B14784.177;33661 B14784.209;39430 B14784.178;40460 B14784.199;44285 B14784.179;38905 B14784.217;41025 B14784.180;45128 B14784.200;45184 B14784.181;41055 B14784.210;41617 B14784.182;45296 B14784.201;45356 B14784.183;45169 B14784.215;45343 B14784.184;45431 B14784.202;45516 B14784.185;45259 B14784.211;45403 B14784.186;45555 B14784.203;45600 B14784.187"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12593 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-116275) 8388608, degreeTerms% "12593 1;12599 -1;22272 -1;23729 -1;25393 -1;32775 -1;28379 -1;33229 -1;32793 -1;38748 -1;28776 -1;33585 -1;35293 -1;39346 -1;38534 -1;40413 -1;43973 -1;44230 -1;32278 -1;43878 -1;35298 -1;43987 -1;38847 -1;44193 -1;39367 -1;44247 -1;40995 -1;45185 -1;41591 -1;45357 -1;45318 -1;45517 -1;45378 -1;45601 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12599 B14784.155;22272 B14784.156;23729 B14784.157;25393 B14784.158;32775 B14784.159;28379 B14784.160;33229 B14784.161;32793 B14784.162;38748 B14784.163;28776 B14784.164;33585 B14784.165;35293 B14784.166;39346 B14784.167;38534 B14784.168;40413 B14784.169;43973 B14784.170;44230 B14784.171;32278 B14784.172;43878 B14784.173;35298 B14784.174;43987 B14784.175;38847 B14784.219;44193 B14784.220;39367 B14784.178;44247 B14784.179;40995 B14784.180;45185 B14784.181;41591 B14784.182;45357 B14784.183;45318 B14784.221;45517 B14784.185;45378 B14784.222;45601 B14784.187"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12593 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-742591) 67108864, degreeTerms% "12593 1;12598 -1;22758 -1;23729 -1;28391 -1;32775 -1;29011 -1;33229 -1;33256 -1;38748 -1;31411 -1;33585 -1;38833 -1;39346 -1;39194 -1;40413 -1;44179 -1;44230 -1;38166 -1;43878 -1;38561 -1;43987 -1;39242 -1;44193 -1;40435 -1;44247 -1;45129 -1;45185 -1;45297 -1;45357 -1;45432 -1;45517 -1;45530 -1;45601 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12598 B14784.155;22758 B14784.188;23729 B14784.157;28391 B14784.189;32775 B14784.159;29011 B14784.190;33229 B14784.161;33256 B14784.191;38748 B14784.163;31411 B14784.192;33585 B14784.165;38833 B14784.193;39346 B14784.167;39194 B14784.194;40413 B14784.169;44179 B14784.195;44230 B14784.171;38166 B14784.223;43878 B14784.173;38561 B14784.197;43987 B14784.175;39242 B14784.198;44193 B14784.220;40435 B14784.199;44247 B14784.179;45129 B14784.224;45185 B14784.181;45297 B14784.201;45357 B14784.183;45432 B14784.202;45517 B14784.185;45530 B14784.203;45601 B14784.187"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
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

end EN.Certificate.ReplayDegreeRows.Rows14864
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14880

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12593 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-300569) 33554432, degreeTerms% "12593 1;12597 -1;22287 -1;25393 -1;28391 -1;32775 -1;23742 -1;32793 -1;33256 -1;38748 -1;32282 -1;35293 -1;38833 -1;39346 -1;43864 -1;43973 -1;44179 -1;44230 -1;28795 -1;35298 -1;38561 -1;43987 -1;33606 -1;39367 -1;40435 -1;44247 -1;40999 -1;41591 -1;45297 -1;45357 -1;45205 -1;45378 -1;45530 -1;45601 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12597 B14784.155;22287 B14784.204;25393 B14784.158;28391 B14784.189;32775 B14784.159;23742 B14784.205;32793 B14784.162;33256 B14784.191;38748 B14784.163;32282 B14784.206;35293 B14784.166;38833 B14784.193;39346 B14784.167;43864 B14784.207;43973 B14784.170;44179 B14784.195;44230 B14784.171;28795 B14784.208;35298 B14784.174;38561 B14784.197;43987 B14784.175;33606 B14784.209;39367 B14784.178;40435 B14784.199;44247 B14784.179;40999 B14784.210;41591 B14784.182;45297 B14784.201;45357 B14784.183;45205 B14784.211;45378 B14784.222;45530 B14784.203;45601 B14784.187"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12593 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1157371) 67108864, degreeTerms% "12593 1;12596 -1;22791 -1;28379 -1;29011 -1;33229 -1;23742 -1;32793 -1;33256 -1;38748 -1;38148 -1;38534 -1;39194 -1;40413 -1;43864 -1;43973 -1;44179 -1;44230 -1;31451 -1;38847 -1;39242 -1;44193 -1;33606 -1;39367 -1;40435 -1;44247 -1;45136 -1;45318 -1;45432 -1;45517 -1;45205 -1;45378 -1;45530 -1;45601 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12596 B14784.155;22791 B14784.212;28379 B14784.160;29011 B14784.190;33229 B14784.161;23742 B14784.205;32793 B14784.162;33256 B14784.191;38748 B14784.163;38148 B14784.213;38534 B14784.168;39194 B14784.194;40413 B14784.169;43864 B14784.207;43973 B14784.170;44179 B14784.195;44230 B14784.171;31451 B14784.214;38847 B14784.219;39242 B14784.198;44193 B14784.220;33606 B14784.209;39367 B14784.178;40435 B14784.199;44247 B14784.179;45136 B14784.215;45318 B14784.221;45432 B14784.202;45517 B14784.185;45205 B14784.211;45378 B14784.222;45530 B14784.203;45601 B14784.187"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12593 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1615867) 67108864, degreeTerms% "12593 1;12595 -1;26746 -1;28776 -1;31411 -1;33585 -1;32282 -1;35293 -1;38833 -1;39346 -1;38148 -1;38534 -1;39194 -1;40413 -1;43864 -1;43973 -1;44179 -1;44230 -1;38903 -1;40995 -1;45129 -1;45185 -1;40999 -1;41591 -1;45297 -1;45357 -1;45136 -1;45318 -1;45432 -1;45517 -1;45205 -1;45378 -1;45530 -1;45601 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12595 B14784.155;26746 B14784.216;28776 B14784.164;31411 B14784.192;33585 B14784.165;32282 B14784.206;35293 B14784.166;38833 B14784.193;39346 B14784.167;38148 B14784.213;38534 B14784.168;39194 B14784.194;40413 B14784.169;43864 B14784.207;43973 B14784.170;44179 B14784.195;44230 B14784.171;38903 B14784.217;40995 B14784.180;45129 B14784.224;45185 B14784.181;40999 B14784.210;41591 B14784.182;45297 B14784.201;45357 B14784.183;45136 B14784.215;45318 B14784.221;45432 B14784.202;45517 B14784.185;45205 B14784.211;45378 B14784.222;45530 B14784.203;45601 B14784.187"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12593 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-722039) 67108864, degreeTerms% "12593 1;12594 -1;26757 -1;32278 -1;38166 -1;43878 -1;28795 -1;35298 -1;38561 -1;43987 -1;31451 -1;38847 -1;39242 -1;44193 -1;33606 -1;39367 -1;40435 -1;44247 -1;38903 -1;40995 -1;45129 -1;45185 -1;40999 -1;41591 -1;45297 -1;45357 -1;45136 -1;45318 -1;45432 -1;45517 -1;45205 -1;45378 -1;45530 -1;45601 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12594 B14784.155;26757 B14784.218;32278 B14784.172;38166 B14784.223;43878 B14784.173;28795 B14784.208;35298 B14784.174;38561 B14784.197;43987 B14784.175;31451 B14784.214;38847 B14784.219;39242 B14784.198;44193 B14784.220;33606 B14784.209;39367 B14784.178;40435 B14784.199;44247 B14784.179;38903 B14784.217;40995 B14784.180;45129 B14784.224;45185 B14784.181;40999 B14784.210;41591 B14784.182;45297 B14784.201;45357 B14784.183;45136 B14784.215;45318 B14784.221;45432 B14784.202;45517 B14784.185;45205 B14784.211;45378 B14784.222;45530 B14784.203;45601 B14784.187"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12600 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-404741) 67108864, degreeTerms% "12600 1;12606 -1;22273 -1;23730 -1;25399 -1;32776 -1;28368 -1;33228 -1;32827 -1;38749 -1;28777 -1;33586 -1;35303 -1;39348 -1;38533 -1;40412 -1;43974 -1;44231 -1;32287 -1;43899 -1;35331 -1;44011 -1;38846 -1;44192 -1;39405 -1;44271 -1;41026 -1;45186 -1;41618 -1;45358 -1;45338 -1;45518 -1;45398 -1;45602 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12606 B14784.155;22273 B14784.156;23730 B14784.157;25399 B14784.158;32776 B14784.159;28368 B14784.160;33228 B14784.161;32827 B14784.162;38749 B14784.163;28777 B14784.164;33586 B14784.165;35303 B14784.166;39348 B14784.167;38533 B14784.168;40412 B14784.169;43974 B14784.170;44231 B14784.171;32287 B14784.172;43899 B14784.173;35331 B14784.174;44011 B14784.175;38846 B14784.176;44192 B14784.177;39405 B14784.178;44271 B14784.179;41026 B14784.180;45186 B14784.181;41618 B14784.182;45358 B14784.183;45338 B14784.184;45518 B14784.185;45398 B14784.186;45602 B14784.187"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12600 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-18785) 67108864, degreeTerms% "12600 1;12605 -1;22759 -1;23730 -1;28415 -1;32776 -1;29007 -1;33228 -1;33280 -1;38749 -1;31412 -1;33586 -1;38834 -1;39348 -1;39193 -1;40412 -1;44180 -1;44231 -1;38168 -1;43899 -1;38585 -1;44011 -1;39208 -1;44192 -1;40449 -1;44271 -1;45130 -1;45186 -1;45298 -1;45358 -1;45433 -1;45518 -1;45548 -1;45602 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12605 B14784.155;22759 B14784.188;23730 B14784.157;28415 B14784.189;32776 B14784.159;29007 B14784.190;33228 B14784.161;33280 B14784.191;38749 B14784.163;31412 B14784.192;33586 B14784.165;38834 B14784.193;39348 B14784.167;39193 B14784.194;40412 B14784.169;44180 B14784.195;44231 B14784.171;38168 B14784.196;43899 B14784.173;38585 B14784.197;44011 B14784.175;39208 B14784.198;44192 B14784.177;40449 B14784.199;44271 B14784.179;45130 B14784.200;45186 B14784.181;45298 B14784.201;45358 B14784.183;45433 B14784.202;45518 B14784.185;45548 B14784.203;45602 B14784.187"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12600 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-460879) 33554432, degreeTerms% "12600 1;12604 -1;22313 -1;25399 -1;28415 -1;32776 -1;23762 -1;32827 -1;33280 -1;38749 -1;32323 -1;35303 -1;38834 -1;39348 -1;43865 -1;43974 -1;44180 -1;44231 -1;28837 -1;35331 -1;38585 -1;44011 -1;33640 -1;39405 -1;40449 -1;44271 -1;41050 -1;41618 -1;45298 -1;45358 -1;45250 -1;45398 -1;45548 -1;45602 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12604 B14784.155;22313 B14784.204;25399 B14784.158;28415 B14784.189;32776 B14784.159;23762 B14784.205;32827 B14784.162;33280 B14784.191;38749 B14784.163;32323 B14784.206;35303 B14784.166;38834 B14784.193;39348 B14784.167;43865 B14784.207;43974 B14784.170;44180 B14784.195;44231 B14784.171;28837 B14784.208;35331 B14784.174;38585 B14784.197;44011 B14784.175;33640 B14784.209;39405 B14784.178;40449 B14784.199;44271 B14784.179;41050 B14784.210;41618 B14784.182;45298 B14784.201;45358 B14784.183;45250 B14784.211;45398 B14784.186;45548 B14784.203;45602 B14784.187"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12600 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-135573) 16777216, degreeTerms% "12600 1;12603 -1;22770 -1;28368 -1;29007 -1;33228 -1;23762 -1;32827 -1;33280 -1;38749 -1;38147 -1;38533 -1;39193 -1;40412 -1;43865 -1;43974 -1;44180 -1;44231 -1;31427 -1;38846 -1;39208 -1;44192 -1;33640 -1;39405 -1;40449 -1;44271 -1;45168 -1;45338 -1;45433 -1;45518 -1;45250 -1;45398 -1;45548 -1;45602 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12603 B14784.155;22770 B14784.212;28368 B14784.160;29007 B14784.190;33228 B14784.161;23762 B14784.205;32827 B14784.162;33280 B14784.191;38749 B14784.163;38147 B14784.213;38533 B14784.168;39193 B14784.194;40412 B14784.169;43865 B14784.207;43974 B14784.170;44180 B14784.195;44231 B14784.171;31427 B14784.214;38846 B14784.176;39208 B14784.198;44192 B14784.177;33640 B14784.209;39405 B14784.178;40449 B14784.199;44271 B14784.179;45168 B14784.215;45338 B14784.184;45433 B14784.202;45518 B14784.185;45250 B14784.211;45398 B14784.186;45548 B14784.203;45602 B14784.187"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12600 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-892703) 67108864, degreeTerms% "12600 1;12602 -1;26747 -1;28777 -1;31412 -1;33586 -1;32323 -1;35303 -1;38834 -1;39348 -1;38147 -1;38533 -1;39193 -1;40412 -1;43865 -1;43974 -1;44180 -1;44231 -1;38906 -1;41026 -1;45130 -1;45186 -1;41050 -1;41618 -1;45298 -1;45358 -1;45168 -1;45338 -1;45433 -1;45518 -1;45250 -1;45398 -1;45548 -1;45602 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12602 B14784.155;26747 B14784.216;28777 B14784.164;31412 B14784.192;33586 B14784.165;32323 B14784.206;35303 B14784.166;38834 B14784.193;39348 B14784.167;38147 B14784.213;38533 B14784.168;39193 B14784.194;40412 B14784.169;43865 B14784.207;43974 B14784.170;44180 B14784.195;44231 B14784.171;38906 B14784.217;41026 B14784.180;45130 B14784.200;45186 B14784.181;41050 B14784.210;41618 B14784.182;45298 B14784.201;45358 B14784.183;45168 B14784.215;45338 B14784.184;45433 B14784.202;45518 B14784.185;45250 B14784.211;45398 B14784.186;45548 B14784.203;45602 B14784.187"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12600 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1525365) 67108864, degreeTerms% "12600 1;12601 -1;26769 -1;32287 -1;38168 -1;43899 -1;28837 -1;35331 -1;38585 -1;44011 -1;31427 -1;38846 -1;39208 -1;44192 -1;33640 -1;39405 -1;40449 -1;44271 -1;38906 -1;41026 -1;45130 -1;45186 -1;41050 -1;41618 -1;45298 -1;45358 -1;45168 -1;45338 -1;45433 -1;45518 -1;45250 -1;45398 -1;45548 -1;45602 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12601 B14784.155;26769 B14784.218;32287 B14784.172;38168 B14784.196;43899 B14784.173;28837 B14784.208;35331 B14784.174;38585 B14784.197;44011 B14784.175;31427 B14784.214;38846 B14784.176;39208 B14784.198;44192 B14784.177;33640 B14784.209;39405 B14784.178;40449 B14784.199;44271 B14784.179;38906 B14784.217;41026 B14784.180;45130 B14784.200;45186 B14784.181;41050 B14784.210;41618 B14784.182;45298 B14784.201;45358 B14784.183;45168 B14784.215;45338 B14784.184;45433 B14784.202;45518 B14784.185;45250 B14784.211;45398 B14784.186;45548 B14784.203;45602 B14784.187"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12607 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-916053) 33554432, degreeTerms% "12607 1;12613 -1;22274 -1;23731 -1;25400 -1;32778 -1;28380 -1;33231 -1;32843 -1;38751 -1;28778 -1;33588 -1;35302 -1;39349 -1;38536 -1;40414 -1;43975 -1;44232 -1;32268 -1;43909 -1;35327 -1;44022 -1;38867 -1;44218 -1;39423 -1;44286 -1;41006 -1;45187 -1;41597 -1;45359 -1;45344 -1;45519 -1;45404 -1;45603 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12613 B14784.155;22274 B14784.156;23731 B14784.157;25400 B14784.158;32778 B14784.159;28380 B14784.160;33231 B14784.161;32843 B14784.162;38751 B14784.163;28778 B14784.164;33588 B14784.165;35302 B14784.166;39349 B14784.167;38536 B14784.168;40414 B14784.169;43975 B14784.170;44232 B14784.171;32268 B14784.172;43909 B14784.173;35327 B14784.174;44022 B14784.175;38867 B14784.176;44218 B14784.177;39423 B14784.178;44286 B14784.179;41006 B14784.180;45187 B14784.181;41597 B14784.182;45359 B14784.183;45344 B14784.221;45519 B14784.185;45404 B14784.222;45603 B14784.187"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12607 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-728725) 33554432, degreeTerms% "12607 1;12612 -1;22760 -1;23731 -1;28417 -1;32778 -1;29012 -1;33231 -1;33298 -1;38751 -1;31413 -1;33588 -1;38835 -1;39349 -1;39195 -1;40414 -1;44181 -1;44232 -1;38164 -1;43909 -1;38602 -1;44022 -1;39259 -1;44218 -1;40462 -1;44286 -1;45131 -1;45187 -1;45299 -1;45359 -1;45434 -1;45519 -1;45556 -1;45603 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12612 B14784.155;22760 B14784.188;23731 B14784.157;28417 B14784.189;32778 B14784.159;29012 B14784.190;33231 B14784.161;33298 B14784.191;38751 B14784.163;31413 B14784.192;33588 B14784.165;38835 B14784.193;39349 B14784.167;39195 B14784.194;40414 B14784.169;44181 B14784.195;44232 B14784.171;38164 B14784.196;43909 B14784.173;38602 B14784.197;44022 B14784.175;39259 B14784.198;44218 B14784.177;40462 B14784.199;44286 B14784.179;45131 B14784.200;45187 B14784.181;45299 B14784.201;45359 B14784.183;45434 B14784.202;45519 B14784.185;45556 B14784.203;45603 B14784.187"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12607 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-337371) 16777216, degreeTerms% "12607 1;12611 -1;22321 -1;25400 -1;28417 -1;32778 -1;23771 -1;32843 -1;33298 -1;38751 -1;32322 -1;35302 -1;38835 -1;39349 -1;43866 -1;43975 -1;44181 -1;44232 -1;28825 -1;35327 -1;38602 -1;44022 -1;33655 -1;39423 -1;40462 -1;44286 -1;41044 -1;41597 -1;45299 -1;45359 -1;45257 -1;45404 -1;45556 -1;45603 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12611 B14784.155;22321 B14784.204;25400 B14784.158;28417 B14784.189;32778 B14784.159;23771 B14784.205;32843 B14784.162;33298 B14784.191;38751 B14784.163;32322 B14784.206;35302 B14784.166;38835 B14784.193;39349 B14784.167;43866 B14784.207;43975 B14784.170;44181 B14784.195;44232 B14784.171;28825 B14784.208;35327 B14784.174;38602 B14784.197;44022 B14784.175;33655 B14784.209;39423 B14784.178;40462 B14784.199;44286 B14784.179;41044 B14784.210;41597 B14784.182;45299 B14784.201;45359 B14784.183;45257 B14784.211;45404 B14784.222;45556 B14784.203;45603 B14784.187"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12607 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-357097) 16777216, degreeTerms% "12607 1;12610 -1;22804 -1;28380 -1;29012 -1;33231 -1;23771 -1;32843 -1;33298 -1;38751 -1;38149 -1;38536 -1;39195 -1;40414 -1;43866 -1;43975 -1;44181 -1;44232 -1;31466 -1;38867 -1;39259 -1;44218 -1;33655 -1;39423 -1;40462 -1;44286 -1;45154 -1;45344 -1;45434 -1;45519 -1;45257 -1;45404 -1;45556 -1;45603 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12610 B14784.155;22804 B14784.212;28380 B14784.160;29012 B14784.190;33231 B14784.161;23771 B14784.205;32843 B14784.162;33298 B14784.191;38751 B14784.163;38149 B14784.213;38536 B14784.168;39195 B14784.194;40414 B14784.169;43866 B14784.207;43975 B14784.170;44181 B14784.195;44232 B14784.171;31466 B14784.214;38867 B14784.176;39259 B14784.198;44218 B14784.177;33655 B14784.209;39423 B14784.178;40462 B14784.199;44286 B14784.179;45154 B14784.215;45344 B14784.221;45434 B14784.202;45519 B14784.185;45257 B14784.211;45404 B14784.222;45556 B14784.203;45603 B14784.187"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12607 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2543683) 33554432, degreeTerms% "12607 1;12609 -1;26748 -1;28778 -1;31413 -1;33588 -1;32322 -1;35302 -1;38835 -1;39349 -1;38149 -1;38536 -1;39195 -1;40414 -1;43866 -1;43975 -1;44181 -1;44232 -1;38885 -1;41006 -1;45131 -1;45187 -1;41044 -1;41597 -1;45299 -1;45359 -1;45154 -1;45344 -1;45434 -1;45519 -1;45257 -1;45404 -1;45556 -1;45603 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12609 B14784.155;26748 B14784.216;28778 B14784.164;31413 B14784.192;33588 B14784.165;32322 B14784.206;35302 B14784.166;38835 B14784.193;39349 B14784.167;38149 B14784.213;38536 B14784.168;39195 B14784.194;40414 B14784.169;43866 B14784.207;43975 B14784.170;44181 B14784.195;44232 B14784.171;38885 B14784.225;41006 B14784.180;45131 B14784.200;45187 B14784.181;41044 B14784.210;41597 B14784.182;45299 B14784.201;45359 B14784.183;45154 B14784.215;45344 B14784.221;45434 B14784.202;45519 B14784.185;45257 B14784.211;45404 B14784.222;45556 B14784.203;45603 B14784.187"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12607 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-791161) 33554432, degreeTerms% "12607 1;12608 -1;26727 -1;32268 -1;38164 -1;43909 -1;28825 -1;35327 -1;38602 -1;44022 -1;31466 -1;38867 -1;39259 -1;44218 -1;33655 -1;39423 -1;40462 -1;44286 -1;38885 -1;41006 -1;45131 -1;45187 -1;41044 -1;41597 -1;45299 -1;45359 -1;45154 -1;45344 -1;45434 -1;45519 -1;45257 -1;45404 -1;45556 -1;45603 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12608 B14784.155;26727 B14784.218;32268 B14784.172;38164 B14784.196;43909 B14784.173;28825 B14784.208;35327 B14784.174;38602 B14784.197;44022 B14784.175;31466 B14784.214;38867 B14784.176;39259 B14784.198;44218 B14784.177;33655 B14784.209;39423 B14784.178;40462 B14784.199;44286 B14784.179;38885 B14784.225;41006 B14784.180;45131 B14784.200;45187 B14784.181;41044 B14784.210;41597 B14784.182;45299 B14784.201;45359 B14784.183;45154 B14784.215;45344 B14784.221;45434 B14784.202;45519 B14784.185;45257 B14784.211;45404 B14784.222;45556 B14784.203;45603 B14784.187"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 5 row15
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

end EN.Certificate.ReplayDegreeRows.Rows14880
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14896

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12614 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-247263) 67108864, degreeTerms% "12614 1;12620 -1;22276 -1;23732 -1;25402 -1;32779 -1;28385 -1;33232 -1;32803 -1;38752 -1;28783 -1;33589 -1;35305 -1;39350 -1;38537 -1;40415 -1;43976 -1;44233 -1;32301 -1;43886 -1;35320 -1;43996 -1;38856 -1;44203 -1;39388 -1;44257 -1;41028 -1;45191 -1;41619 -1;45364 -1;45327 -1;45520 -1;45387 -1;45604 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12620 B14784.155;22276 B14784.156;23732 B14784.157;25402 B14784.158;32779 B14784.159;28385 B14784.160;33232 B14784.161;32803 B14784.162;38752 B14784.163;28783 B14784.164;33589 B14784.165;35305 B14784.166;39350 B14784.167;38537 B14784.168;40415 B14784.169;43976 B14784.170;44233 B14784.171;32301 B14784.172;43886 B14784.173;35320 B14784.174;43996 B14784.175;38856 B14784.219;44203 B14784.220;39388 B14784.178;44257 B14784.179;41028 B14784.180;45191 B14784.181;41619 B14784.182;45364 B14784.183;45327 B14784.221;45520 B14784.185;45387 B14784.222;45604 B14784.187"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12614 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-205205) 67108864, degreeTerms% "12614 1;12619 -1;22755 -1;23732 -1;28372 -1;32779 -1;29004 -1;33232 -1;33246 -1;38752 -1;31408 -1;33589 -1;38833 -1;39350 -1;39190 -1;40415 -1;44179 -1;44233 -1;38158 -1;43886 -1;38551 -1;43996 -1;39235 -1;44203 -1;40426 -1;44257 -1;45135 -1;45191 -1;45304 -1;45364 -1;45435 -1;45520 -1;45537 -1;45604 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12619 B14784.155;22755 B14784.188;23732 B14784.157;28372 B14784.189;32779 B14784.159;29004 B14784.190;33232 B14784.161;33246 B14784.191;38752 B14784.163;31408 B14784.192;33589 B14784.165;38833 B14784.226;39350 B14784.167;39190 B14784.194;40415 B14784.169;44179 B14784.227;44233 B14784.171;38158 B14784.196;43886 B14784.173;38551 B14784.197;43996 B14784.175;39235 B14784.198;44203 B14784.220;40426 B14784.199;44257 B14784.179;45135 B14784.200;45191 B14784.181;45304 B14784.201;45364 B14784.183;45435 B14784.202;45520 B14784.185;45537 B14784.203;45604 B14784.187"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12614 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-334231) 33554432, degreeTerms% "12614 1;12618 -1;22295 -1;25402 -1;28372 -1;32779 -1;23749 -1;32803 -1;33246 -1;38752 -1;32291 -1;35305 -1;38833 -1;39350 -1;43867 -1;43976 -1;44179 -1;44233 -1;28804 -1;35320 -1;38551 -1;43996 -1;33616 -1;39388 -1;40426 -1;44257 -1;41037 -1;41619 -1;45304 -1;45364 -1;45215 -1;45387 -1;45537 -1;45604 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12618 B14784.155;22295 B14784.204;25402 B14784.158;28372 B14784.189;32779 B14784.159;23749 B14784.205;32803 B14784.162;33246 B14784.191;38752 B14784.163;32291 B14784.206;35305 B14784.166;38833 B14784.226;39350 B14784.167;43867 B14784.207;43976 B14784.170;44179 B14784.227;44233 B14784.171;28804 B14784.208;35320 B14784.174;38551 B14784.197;43996 B14784.175;33616 B14784.209;39388 B14784.178;40426 B14784.199;44257 B14784.179;41037 B14784.210;41619 B14784.182;45304 B14784.201;45364 B14784.183;45215 B14784.211;45387 B14784.222;45537 B14784.203;45604 B14784.187"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12614 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1272851) 67108864, degreeTerms% "12614 1;12617 -1;22796 -1;28385 -1;29004 -1;33232 -1;23749 -1;32803 -1;33246 -1;38752 -1;38150 -1;38537 -1;39190 -1;40415 -1;43867 -1;43976 -1;44179 -1;44233 -1;31457 -1;38856 -1;39235 -1;44203 -1;33616 -1;39388 -1;40426 -1;44257 -1;45148 -1;45327 -1;45435 -1;45520 -1;45215 -1;45387 -1;45537 -1;45604 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12617 B14784.155;22796 B14784.212;28385 B14784.160;29004 B14784.190;33232 B14784.161;23749 B14784.205;32803 B14784.162;33246 B14784.191;38752 B14784.163;38150 B14784.213;38537 B14784.168;39190 B14784.194;40415 B14784.169;43867 B14784.207;43976 B14784.170;44179 B14784.227;44233 B14784.171;31457 B14784.214;38856 B14784.219;39235 B14784.198;44203 B14784.220;33616 B14784.209;39388 B14784.178;40426 B14784.199;44257 B14784.179;45148 B14784.228;45327 B14784.221;45435 B14784.202;45520 B14784.185;45215 B14784.211;45387 B14784.222;45537 B14784.203;45604 B14784.187"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12614 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-632441) 67108864, degreeTerms% "12614 1;12616 -1;26749 -1;28783 -1;31408 -1;33589 -1;32291 -1;35305 -1;38833 -1;39350 -1;38150 -1;38537 -1;39190 -1;40415 -1;43867 -1;43976 -1;44179 -1;44233 -1;38907 -1;41028 -1;45135 -1;45191 -1;41037 -1;41619 -1;45304 -1;45364 -1;45148 -1;45327 -1;45435 -1;45520 -1;45215 -1;45387 -1;45537 -1;45604 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12616 B14784.155;26749 B14784.216;28783 B14784.164;31408 B14784.192;33589 B14784.165;32291 B14784.206;35305 B14784.166;38833 B14784.226;39350 B14784.167;38150 B14784.213;38537 B14784.168;39190 B14784.194;40415 B14784.169;43867 B14784.207;43976 B14784.170;44179 B14784.227;44233 B14784.171;38907 B14784.217;41028 B14784.180;45135 B14784.200;45191 B14784.181;41037 B14784.210;41619 B14784.182;45304 B14784.201;45364 B14784.183;45148 B14784.228;45327 B14784.221;45435 B14784.202;45520 B14784.185;45215 B14784.211;45387 B14784.222;45537 B14784.203;45604 B14784.187"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12614 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-133635) 16777216, degreeTerms% "12614 1;12615 -1;26762 -1;32301 -1;38158 -1;43886 -1;28804 -1;35320 -1;38551 -1;43996 -1;31457 -1;38856 -1;39235 -1;44203 -1;33616 -1;39388 -1;40426 -1;44257 -1;38907 -1;41028 -1;45135 -1;45191 -1;41037 -1;41619 -1;45304 -1;45364 -1;45148 -1;45327 -1;45435 -1;45520 -1;45215 -1;45387 -1;45537 -1;45604 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12615 B14784.155;26762 B14784.218;32301 B14784.172;38158 B14784.196;43886 B14784.173;28804 B14784.208;35320 B14784.174;38551 B14784.197;43996 B14784.175;31457 B14784.214;38856 B14784.219;39235 B14784.198;44203 B14784.220;33616 B14784.209;39388 B14784.178;40426 B14784.199;44257 B14784.179;38907 B14784.217;41028 B14784.180;45135 B14784.200;45191 B14784.181;41037 B14784.210;41619 B14784.182;45304 B14784.201;45364 B14784.183;45148 B14784.228;45327 B14784.221;45435 B14784.202;45520 B14784.185;45215 B14784.211;45387 B14784.222;45537 B14784.203;45604 B14784.187"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12621 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-927265) 67108864, degreeTerms% "12621 1;12627 -1;22277 -1;23733 -1;25406 -1;32781 -1;28386 -1;33234 -1;32845 -1;38754 -1;28784 -1;33591 -1;35308 -1;39352 -1;38538 -1;40416 -1;43977 -1;44234 -1;32297 -1;43910 -1;35336 -1;44024 -1;38871 -1;44220 -1;39432 -1;44289 -1;41033 -1;45192 -1;41624 -1;45365 -1;45345 -1;45521 -1;45405 -1;45605 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12627 B14784.155;22277 B14784.156;23733 B14784.157;25406 B14784.158;32781 B14784.159;28386 B14784.160;33234 B14784.161;32845 B14784.162;38754 B14784.163;28784 B14784.164;33591 B14784.165;35308 B14784.166;39352 B14784.167;38538 B14784.168;40416 B14784.169;43977 B14784.170;44234 B14784.171;32297 B14784.172;43910 B14784.173;35336 B14784.174;44024 B14784.175;38871 B14784.176;44220 B14784.177;39432 B14784.178;44289 B14784.179;41033 B14784.180;45192 B14784.181;41624 B14784.182;45365 B14784.183;45345 B14784.184;45521 B14784.185;45405 B14784.186;45605 B14784.187"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12621 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-202033) 16777216, degreeTerms% "12621 1;12626 -1;22756 -1;23733 -1;28413 -1;32781 -1;29005 -1;33234 -1;33296 -1;38754 -1;31410 -1;33591 -1;38835 -1;39352 -1;39192 -1;40416 -1;44181 -1;44234 -1;38148 -1;43910 -1;38596 -1;44024 -1;39253 -1;44220 -1;40458 -1;44289 -1;45136 -1;45192 -1;45305 -1;45365 -1;45436 -1;45521 -1;45557 -1;45605 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12626 B14784.155;22756 B14784.188;23733 B14784.157;28413 B14784.189;32781 B14784.159;29005 B14784.190;33234 B14784.161;33296 B14784.191;38754 B14784.163;31410 B14784.192;33591 B14784.165;38835 B14784.226;39352 B14784.167;39192 B14784.194;40416 B14784.169;44181 B14784.227;44234 B14784.171;38148 B14784.196;43910 B14784.173;38596 B14784.197;44024 B14784.175;39253 B14784.198;44220 B14784.177;40458 B14784.199;44289 B14784.179;45136 B14784.200;45192 B14784.181;45305 B14784.201;45365 B14784.183;45436 B14784.202;45521 B14784.185;45557 B14784.203;45605 B14784.187"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12621 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1810479) 67108864, degreeTerms% "12621 1;12625 -1;22322 -1;25406 -1;28413 -1;32781 -1;23772 -1;32845 -1;33296 -1;38754 -1;32324 -1;35308 -1;38835 -1;39352 -1;43868 -1;43977 -1;44181 -1;44234 -1;28830 -1;35336 -1;38596 -1;44024 -1;33658 -1;39432 -1;40458 -1;44289 -1;41057 -1;41624 -1;45305 -1;45365 -1;45260 -1;45405 -1;45557 -1;45605 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12625 B14784.155;22322 B14784.204;25406 B14784.158;28413 B14784.189;32781 B14784.159;23772 B14784.205;32845 B14784.162;33296 B14784.191;38754 B14784.163;32324 B14784.206;35308 B14784.166;38835 B14784.226;39352 B14784.167;43868 B14784.207;43977 B14784.170;44181 B14784.227;44234 B14784.171;28830 B14784.208;35336 B14784.174;38596 B14784.197;44024 B14784.175;33658 B14784.209;39432 B14784.178;40458 B14784.199;44289 B14784.179;41057 B14784.210;41624 B14784.182;45305 B14784.201;45365 B14784.183;45260 B14784.211;45405 B14784.186;45557 B14784.203;45605 B14784.187"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12621 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-142845) 8388608, degreeTerms% "12621 1;12624 -1;22805 -1;28386 -1;29005 -1;33234 -1;23772 -1;32845 -1;33296 -1;38754 -1;38151 -1;38538 -1;39192 -1;40416 -1;43868 -1;43977 -1;44181 -1;44234 -1;31469 -1;38871 -1;39253 -1;44220 -1;33658 -1;39432 -1;40458 -1;44289 -1;45164 -1;45345 -1;45436 -1;45521 -1;45260 -1;45405 -1;45557 -1;45605 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12624 B14784.155;22805 B14784.212;28386 B14784.160;29005 B14784.190;33234 B14784.161;23772 B14784.205;32845 B14784.162;33296 B14784.191;38754 B14784.163;38151 B14784.213;38538 B14784.168;39192 B14784.194;40416 B14784.169;43868 B14784.207;43977 B14784.170;44181 B14784.227;44234 B14784.171;31469 B14784.214;38871 B14784.176;39253 B14784.198;44220 B14784.177;33658 B14784.209;39432 B14784.178;40458 B14784.199;44289 B14784.179;45164 B14784.215;45345 B14784.184;45436 B14784.202;45521 B14784.185;45260 B14784.211;45405 B14784.186;45557 B14784.203;45605 B14784.187"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12621 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1494739) 67108864, degreeTerms% "12621 1;12623 -1;26750 -1;28784 -1;31410 -1;33591 -1;32324 -1;35308 -1;38835 -1;39352 -1;38151 -1;38538 -1;39192 -1;40416 -1;43868 -1;43977 -1;44181 -1;44234 -1;38894 -1;41033 -1;45136 -1;45192 -1;41057 -1;41624 -1;45305 -1;45365 -1;45164 -1;45345 -1;45436 -1;45521 -1;45260 -1;45405 -1;45557 -1;45605 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12623 B14784.155;26750 B14784.216;28784 B14784.164;31410 B14784.192;33591 B14784.165;32324 B14784.206;35308 B14784.166;38835 B14784.226;39352 B14784.167;38151 B14784.213;38538 B14784.168;39192 B14784.194;40416 B14784.169;43868 B14784.207;43977 B14784.170;44181 B14784.227;44234 B14784.171;38894 B14784.225;41033 B14784.180;45136 B14784.200;45192 B14784.181;41057 B14784.210;41624 B14784.182;45305 B14784.201;45365 B14784.183;45164 B14784.215;45345 B14784.184;45436 B14784.202;45521 B14784.185;45260 B14784.211;45405 B14784.186;45557 B14784.203;45605 B14784.187"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12621 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1778463) 67108864, degreeTerms% "12621 1;12622 -1;26736 -1;32297 -1;38148 -1;43910 -1;28830 -1;35336 -1;38596 -1;44024 -1;31469 -1;38871 -1;39253 -1;44220 -1;33658 -1;39432 -1;40458 -1;44289 -1;38894 -1;41033 -1;45136 -1;45192 -1;41057 -1;41624 -1;45305 -1;45365 -1;45164 -1;45345 -1;45436 -1;45521 -1;45260 -1;45405 -1;45557 -1;45605 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12622 B14784.155;26736 B14784.218;32297 B14784.172;38148 B14784.196;43910 B14784.173;28830 B14784.208;35336 B14784.174;38596 B14784.197;44024 B14784.175;31469 B14784.214;38871 B14784.176;39253 B14784.198;44220 B14784.177;33658 B14784.209;39432 B14784.178;40458 B14784.199;44289 B14784.179;38894 B14784.225;41033 B14784.180;45136 B14784.200;45192 B14784.181;41057 B14784.210;41624 B14784.182;45305 B14784.201;45365 B14784.183;45164 B14784.215;45345 B14784.184;45436 B14784.202;45521 B14784.185;45260 B14784.211;45405 B14784.186;45557 B14784.203;45605 B14784.187"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12628 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1362831) 67108864, degreeTerms% "12628 1;12631 -1;22278 -1;23734 -1;25403 -1;32782 -2;28382 -1;33235 -1;38755 -1;28785 -1;33595 -1;35306 -2;39355 -2;38540 -1;40418 -1;43978 -2;44236 -2;32299 -1;43869 -1;38837 -1;44182 -1;41029 -1;45194 -1;41620 -1;45367 -2;45307 -1;45522 -1;45606 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12631 B14784.229;22278 B14784.156;23734 B14784.157;25403 B14784.158;32782 B14784.159;28382 B14784.160;33235 B14784.161;32782 B14784.162;38755 B14784.163;28785 B14784.164;33595 B14784.165;35306 B14784.166;39355 B14784.167;38540 B14784.168;40418 B14784.169;43978 B14784.170;44236 B14784.171;32299 B14784.172;43869 B14784.173;35306 B14784.174;43978 B14784.175;38837 B14784.176;44182 B14784.177;39355 B14784.178;44236 B14784.179;41029 B14784.180;45194 B14784.181;41620 B14784.182;45367 B14784.183;45307 B14784.221;45522 B14784.185;45367 B14784.222;45606 B14784.187"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12628 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-306679) 33554432, degreeTerms% "12628 1;12630 -1;22761 -1;23734 -1;28382 -1;32782 -1;29008 -1;33235 -2;38755 -1;31417 -1;33595 -1;38837 -1;39355 -1;39197 -2;40418 -2;44182 -2;44236 -2;38153 -1;43869 -1;38540 -1;43978 -1;45138 -1;45194 -1;45307 -1;45367 -1;45437 -1;45522 -2;45606 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12630 B14784.229;22761 B14784.188;23734 B14784.157;28382 B14784.189;32782 B14784.159;29008 B14784.190;33235 B14784.161;33235 B14784.191;38755 B14784.163;31417 B14784.192;33595 B14784.165;38837 B14784.226;39355 B14784.167;39197 B14784.194;40418 B14784.169;44182 B14784.227;44236 B14784.171;38153 B14784.223;43869 B14784.173;38540 B14784.197;43978 B14784.175;39197 B14784.198;44182 B14784.177;40418 B14784.199;44236 B14784.179;45138 B14784.200;45194 B14784.181;45307 B14784.201;45367 B14784.183;45437 B14784.202;45522 B14784.185;45522 B14784.203;45606 B14784.187"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12628 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1362831) 67108864, degreeTerms% "12628 1;12631 -1;22278 -1;25403 -1;28382 -1;32782 -2;23734 -1;33235 -1;38755 -1;32299 -1;35306 -2;38837 -1;39355 -2;43869 -1;43978 -2;44182 -1;44236 -2;28785 -1;38540 -1;33595 -1;40418 -1;41029 -1;41620 -1;45307 -1;45367 -2;45194 -1;45522 -1;45606 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12631 B14784.229;22278 B14784.156;23734 B14784.157;25403 B14784.158;32782 B14784.159;28382 B14784.160;33235 B14784.161;32782 B14784.162;38755 B14784.163;28785 B14784.164;33595 B14784.165;35306 B14784.166;39355 B14784.167;38540 B14784.168;40418 B14784.169;43978 B14784.170;44236 B14784.171;32299 B14784.172;43869 B14784.173;35306 B14784.174;43978 B14784.175;38837 B14784.176;44182 B14784.177;39355 B14784.178;44236 B14784.179;41029 B14784.180;45194 B14784.181;41620 B14784.182;45367 B14784.183;45307 B14784.221;45522 B14784.185;45367 B14784.222;45606 B14784.187"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12628 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-306679) 33554432, degreeTerms% "12628 1;12630 -1;22761 -1;28382 -1;29008 -1;33235 -2;23734 -1;32782 -1;38755 -1;38153 -1;38540 -1;39197 -2;40418 -2;43869 -1;43978 -1;44182 -2;44236 -2;31417 -1;38837 -1;33595 -1;39355 -1;45138 -1;45307 -1;45437 -1;45522 -2;45194 -1;45367 -1;45606 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12630 B14784.229;22761 B14784.188;23734 B14784.157;28382 B14784.189;32782 B14784.159;29008 B14784.190;33235 B14784.161;33235 B14784.191;38755 B14784.163;31417 B14784.192;33595 B14784.165;38837 B14784.226;39355 B14784.167;39197 B14784.194;40418 B14784.169;44182 B14784.227;44236 B14784.171;38153 B14784.223;43869 B14784.173;38540 B14784.197;43978 B14784.175;39197 B14784.198;44182 B14784.177;40418 B14784.199;44236 B14784.179;45138 B14784.200;45194 B14784.181;45307 B14784.201;45367 B14784.183;45437 B14784.202;45522 B14784.185;45522 B14784.203;45606 B14784.187"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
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

end EN.Certificate.ReplayDegreeRows.Rows14896
end
end

/- ENReplay.Batches.Degree.B0233 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows14912

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12628 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1163511) 67108864, degreeTerms% "12628 1;12629 -1;26751 -1;28785 -1;31417 -1;33595 -1;32299 -1;35306 -1;38837 -1;39355 -1;38153 -1;38540 -1;39197 -1;40418 -1;43869 -1;43978 -1;44182 -1;44236 -1;38908 -1;41029 -2;45138 -2;45194 -2;41620 -1;45307 -2;45367 -2;45437 -1;45522 -2;45606 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12629 B14784.229;26751 B14784.216;28785 B14784.164;31417 B14784.192;33595 B14784.165;32299 B14784.206;35306 B14784.166;38837 B14784.226;39355 B14784.167;38153 B14784.213;38540 B14784.168;39197 B14784.194;40418 B14784.169;43869 B14784.207;43978 B14784.170;44182 B14784.227;44236 B14784.171;38908 B14784.217;41029 B14784.180;45138 B14784.200;45194 B14784.181;41029 B14784.210;41620 B14784.182;45307 B14784.201;45367 B14784.183;45138 B14784.228;45307 B14784.221;45437 B14784.202;45522 B14784.185;45194 B14784.211;45367 B14784.222;45522 B14784.203;45606 B14784.187"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12628 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1163511) 67108864, degreeTerms% "12628 1;12629 -1;26751 -1;32299 -1;38153 -1;43869 -1;28785 -1;35306 -1;38540 -1;43978 -1;31417 -1;38837 -1;39197 -1;44182 -1;33595 -1;39355 -1;40418 -1;44236 -1;38908 -1;41029 -2;45138 -2;45194 -2;41620 -1;45307 -2;45367 -2;45437 -1;45522 -2;45606 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12629 B14784.229;26751 B14784.216;28785 B14784.164;31417 B14784.192;33595 B14784.165;32299 B14784.206;35306 B14784.166;38837 B14784.226;39355 B14784.167;38153 B14784.213;38540 B14784.168;39197 B14784.194;40418 B14784.169;43869 B14784.207;43978 B14784.170;44182 B14784.227;44236 B14784.171;38908 B14784.217;41029 B14784.180;45138 B14784.200;45194 B14784.181;41029 B14784.210;41620 B14784.182;45307 B14784.201;45367 B14784.183;45138 B14784.228;45307 B14784.221;45437 B14784.202;45522 B14784.185;45194 B14784.211;45367 B14784.222;45522 B14784.203;45606 B14784.187"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12632 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-186889) 16777216, degreeTerms% "12632 1;12638 -1;22279 -1;23735 -1;25404 -1;32783 -1;28387 -1;33238 -1;32820 -1;38757 -1;28780 -1;33592 -1;35304 -1;39353 -1;38542 -1;40419 -1;43979 -1;44237 -1;32300 -1;43893 -1;35313 -1;44005 -1;38863 -1;44211 -1;39397 -1;44264 -1;41027 -1;45193 -1;41602 -1;45366 -1;45334 -1;45523 -1;45394 -1;45607 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12638 B14784.155;22279 B14784.156;23735 B14784.157;25404 B14784.158;32783 B14784.159;28387 B14784.160;33238 B14784.161;32820 B14784.162;38757 B14784.163;28780 B14784.164;33592 B14784.165;35304 B14784.166;39353 B14784.167;38542 B14784.168;40419 B14784.169;43979 B14784.170;44237 B14784.171;32300 B14784.172;43893 B14784.173;35313 B14784.174;44005 B14784.175;38863 B14784.219;44211 B14784.220;39397 B14784.178;44264 B14784.179;41027 B14784.180;45193 B14784.181;41602 B14784.230;45366 B14784.183;45334 B14784.221;45523 B14784.185;45394 B14784.222;45607 B14784.187"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12632 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-712917) 33554432, degreeTerms% "12632 1;12637 -1;22762 -1;23735 -1;28399 -1;32783 -1;29013 -1;33238 -1;33273 -1;38757 -1;31414 -1;33592 -1;38836 -1;39353 -1;39199 -1;40419 -1;44183 -1;44237 -1;38167 -1;43893 -1;38578 -1;44005 -1;39248 -1;44211 -1;40443 -1;44264 -1;45137 -1;45193 -1;45306 -1;45366 -1;45438 -1;45523 -1;45543 -1;45607 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12637 B14784.155;22762 B14784.188;23735 B14784.157;28399 B14784.189;32783 B14784.159;29013 B14784.190;33238 B14784.161;33273 B14784.191;38757 B14784.163;31414 B14784.192;33592 B14784.165;38836 B14784.193;39353 B14784.167;39199 B14784.194;40419 B14784.169;44183 B14784.195;44237 B14784.171;38167 B14784.196;43893 B14784.173;38578 B14784.197;44005 B14784.175;39248 B14784.198;44211 B14784.220;40443 B14784.199;44264 B14784.179;45137 B14784.200;45193 B14784.181;45306 B14784.201;45366 B14784.183;45438 B14784.202;45523 B14784.185;45543 B14784.203;45607 B14784.187"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12632 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1082883) 67108864, degreeTerms% "12632 1;12636 -1;22302 -1;25404 -1;28399 -1;32783 -1;23757 -1;32820 -1;33273 -1;38757 -1;32272 -1;35304 -1;38836 -1;39353 -1;43870 -1;43979 -1;44183 -1;44237 -1;28812 -1;35313 -1;38578 -1;44005 -1;33633 -1;39397 -1;40443 -1;44264 -1;41010 -1;41602 -1;45306 -1;45366 -1;45224 -1;45394 -1;45543 -1;45607 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12636 B14784.155;22302 B14784.204;25404 B14784.158;28399 B14784.189;32783 B14784.159;23757 B14784.205;32820 B14784.162;33273 B14784.191;38757 B14784.163;32272 B14784.206;35304 B14784.166;38836 B14784.193;39353 B14784.167;43870 B14784.207;43979 B14784.170;44183 B14784.195;44237 B14784.171;28812 B14784.208;35313 B14784.174;38578 B14784.197;44005 B14784.175;33633 B14784.209;39397 B14784.178;40443 B14784.199;44264 B14784.179;41010 B14784.210;41602 B14784.230;45306 B14784.201;45366 B14784.183;45224 B14784.211;45394 B14784.222;45543 B14784.203;45607 B14784.187"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12632 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1438575) 67108864, degreeTerms% "12632 1;12635 -1;22800 -1;28387 -1;29013 -1;33238 -1;23757 -1;32820 -1;33273 -1;38757 -1;38155 -1;38542 -1;39199 -1;40419 -1;43870 -1;43979 -1;44183 -1;44237 -1;31462 -1;38863 -1;39248 -1;44211 -1;33633 -1;39397 -1;40443 -1;44264 -1;45146 -1;45334 -1;45438 -1;45523 -1;45224 -1;45394 -1;45543 -1;45607 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12635 B14784.155;22800 B14784.212;28387 B14784.160;29013 B14784.190;33238 B14784.161;23757 B14784.205;32820 B14784.162;33273 B14784.191;38757 B14784.163;38155 B14784.213;38542 B14784.168;39199 B14784.194;40419 B14784.169;43870 B14784.207;43979 B14784.170;44183 B14784.195;44237 B14784.171;31462 B14784.214;38863 B14784.219;39248 B14784.198;44211 B14784.220;33633 B14784.209;39397 B14784.178;40443 B14784.199;44264 B14784.179;45146 B14784.215;45334 B14784.221;45438 B14784.202;45523 B14784.185;45224 B14784.211;45394 B14784.222;45543 B14784.203;45607 B14784.187"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12632 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2408979) 67108864, degreeTerms% "12632 1;12634 -1;26721 -1;28780 -1;31414 -1;33592 -1;32272 -1;35304 -1;38836 -1;39353 -1;38155 -1;38542 -1;39199 -1;40419 -1;43870 -1;43979 -1;44183 -1;44237 -1;38882 -1;41027 -1;45137 -1;45193 -1;41010 -1;41602 -1;45306 -1;45366 -1;45146 -1;45334 -1;45438 -1;45523 -1;45224 -1;45394 -1;45543 -1;45607 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12634 B14784.155;26721 B14784.216;28780 B14784.164;31414 B14784.192;33592 B14784.165;32272 B14784.206;35304 B14784.166;38836 B14784.193;39353 B14784.167;38155 B14784.213;38542 B14784.168;39199 B14784.194;40419 B14784.169;43870 B14784.207;43979 B14784.170;44183 B14784.195;44237 B14784.171;38882 B14784.217;41027 B14784.180;45137 B14784.200;45193 B14784.181;41010 B14784.210;41602 B14784.230;45306 B14784.201;45366 B14784.183;45146 B14784.215;45334 B14784.221;45438 B14784.202;45523 B14784.185;45224 B14784.211;45394 B14784.222;45543 B14784.203;45607 B14784.187"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12632 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2329967) 67108864, degreeTerms% "12632 1;12633 -1;26766 -1;32300 -1;38167 -1;43893 -1;28812 -1;35313 -1;38578 -1;44005 -1;31462 -1;38863 -1;39248 -1;44211 -1;33633 -1;39397 -1;40443 -1;44264 -1;38882 -1;41027 -1;45137 -1;45193 -1;41010 -1;41602 -1;45306 -1;45366 -1;45146 -1;45334 -1;45438 -1;45523 -1;45224 -1;45394 -1;45543 -1;45607 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12633 B14784.155;26766 B14784.218;32300 B14784.172;38167 B14784.196;43893 B14784.173;28812 B14784.208;35313 B14784.174;38578 B14784.197;44005 B14784.175;31462 B14784.214;38863 B14784.219;39248 B14784.198;44211 B14784.220;33633 B14784.209;39397 B14784.178;40443 B14784.199;44264 B14784.179;38882 B14784.217;41027 B14784.180;45137 B14784.200;45193 B14784.181;41010 B14784.210;41602 B14784.230;45306 B14784.201;45366 B14784.183;45146 B14784.215;45334 B14784.221;45438 B14784.202;45523 B14784.185;45224 B14784.211;45394 B14784.222;45543 B14784.203;45607 B14784.187"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12639 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-539819) 67108864, degreeTerms% "12639 1;12645 -1;22280 -1;23736 -1;25407 -1;32785 -1;28383 -1;33236 -1;32838 -1;38759 -1;28781 -1;33593 -1;35307 -1;39357 -1;38539 -1;40417 -1;43981 -1;44238 -1;32302 -1;43904 -1;35338 -1;44016 -1;38862 -1;44210 -1;39418 -1;44278 -1;41031 -1;45195 -1;41622 -1;45368 -1;45341 -1;45524 -1;45401 -1;45608 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12645 B14784.155;22280 B14784.156;23736 B14784.157;25407 B14784.158;32785 B14784.159;28383 B14784.160;33236 B14784.161;32838 B14784.162;38759 B14784.163;28781 B14784.164;33593 B14784.165;35307 B14784.166;39357 B14784.167;38539 B14784.168;40417 B14784.169;43981 B14784.170;44238 B14784.171;32302 B14784.172;43904 B14784.173;35338 B14784.174;44016 B14784.175;38862 B14784.176;44210 B14784.177;39418 B14784.178;44278 B14784.179;41031 B14784.180;45195 B14784.181;41622 B14784.182;45368 B14784.183;45341 B14784.184;45524 B14784.185;45401 B14784.186;45608 B14784.187"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12639 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-129965) 16777216, degreeTerms% "12639 1;12644 -1;22763 -1;23736 -1;28416 -1;32785 -1;29009 -1;33236 -1;33291 -1;38759 -1;31415 -1;33593 -1;38838 -1;39357 -1;39196 -1;40417 -1;44185 -1;44238 -1;38169 -1;43904 -1;38591 -1;44016 -1;39227 -1;44210 -1;40455 -1;44278 -1;45139 -1;45195 -1;45308 -1;45368 -1;45439 -1;45524 -1;45552 -1;45608 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12644 B14784.155;22763 B14784.188;23736 B14784.157;28416 B14784.189;32785 B14784.159;29009 B14784.190;33236 B14784.161;33291 B14784.191;38759 B14784.163;31415 B14784.192;33593 B14784.165;38838 B14784.226;39357 B14784.167;39196 B14784.194;40417 B14784.169;44185 B14784.227;44238 B14784.171;38169 B14784.196;43904 B14784.173;38591 B14784.197;44016 B14784.175;39227 B14784.198;44210 B14784.177;40455 B14784.199;44278 B14784.179;45139 B14784.200;45195 B14784.181;45308 B14784.201;45368 B14784.183;45439 B14784.202;45524 B14784.185;45552 B14784.203;45608 B14784.187"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12639 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-830329) 67108864, degreeTerms% "12639 1;12643 -1;22317 -1;25407 -1;28416 -1;32785 -1;23767 -1;32838 -1;33291 -1;38759 -1;32312 -1;35307 -1;38838 -1;39357 -1;43871 -1;43981 -1;44185 -1;44238 -1;28839 -1;35338 -1;38591 -1;44016 -1;33651 -1;39418 -1;40455 -1;44278 -1;41059 -1;41622 -1;45308 -1;45368 -1;45254 -1;45401 -1;45552 -1;45608 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12643 B14784.155;22317 B14784.204;25407 B14784.158;28416 B14784.189;32785 B14784.159;23767 B14784.205;32838 B14784.162;33291 B14784.191;38759 B14784.163;32312 B14784.206;35307 B14784.166;38838 B14784.226;39357 B14784.167;43871 B14784.207;43981 B14784.170;44185 B14784.227;44238 B14784.171;28839 B14784.208;35338 B14784.174;38591 B14784.197;44016 B14784.175;33651 B14784.209;39418 B14784.178;40455 B14784.199;44278 B14784.179;41059 B14784.210;41622 B14784.182;45308 B14784.201;45368 B14784.183;45254 B14784.211;45401 B14784.186;45552 B14784.203;45608 B14784.187"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12639 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-238789) 16777216, degreeTerms% "12639 1;12642 -1;22778 -1;28383 -1;29009 -1;33236 -1;23767 -1;32838 -1;33291 -1;38759 -1;38152 -1;38539 -1;39196 -1;40417 -1;43871 -1;43981 -1;44185 -1;44238 -1;31444 -1;38862 -1;39227 -1;44210 -1;33651 -1;39418 -1;40455 -1;44278 -1;45170 -1;45341 -1;45439 -1;45524 -1;45254 -1;45401 -1;45552 -1;45608 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12642 B14784.155;22778 B14784.212;28383 B14784.160;29009 B14784.190;33236 B14784.161;23767 B14784.205;32838 B14784.162;33291 B14784.191;38759 B14784.163;38152 B14784.213;38539 B14784.168;39196 B14784.194;40417 B14784.169;43871 B14784.207;43981 B14784.170;44185 B14784.227;44238 B14784.171;31444 B14784.214;38862 B14784.176;39227 B14784.198;44210 B14784.177;33651 B14784.209;39418 B14784.178;40455 B14784.199;44278 B14784.179;45170 B14784.215;45341 B14784.184;45439 B14784.202;45524 B14784.185;45254 B14784.211;45401 B14784.186;45552 B14784.203;45608 B14784.187"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12639 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-356863) 33554432, degreeTerms% "12639 1;12641 -1;26730 -1;28781 -1;31415 -1;33593 -1;32312 -1;35307 -1;38838 -1;39357 -1;38152 -1;38539 -1;39196 -1;40417 -1;43871 -1;43981 -1;44185 -1;44238 -1;38891 -1;41031 -1;45139 -1;45195 -1;41059 -1;41622 -1;45308 -1;45368 -1;45170 -1;45341 -1;45439 -1;45524 -1;45254 -1;45401 -1;45552 -1;45608 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12641 B14784.155;26730 B14784.216;28781 B14784.164;31415 B14784.192;33593 B14784.165;32312 B14784.206;35307 B14784.166;38838 B14784.226;39357 B14784.167;38152 B14784.213;38539 B14784.168;39196 B14784.194;40417 B14784.169;43871 B14784.207;43981 B14784.170;44185 B14784.227;44238 B14784.171;38891 B14784.217;41031 B14784.180;45139 B14784.200;45195 B14784.181;41059 B14784.210;41622 B14784.182;45308 B14784.201;45368 B14784.183;45170 B14784.215;45341 B14784.184;45439 B14784.202;45524 B14784.185;45254 B14784.211;45401 B14784.186;45552 B14784.203;45608 B14784.187"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12639 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-525099) 33554432, degreeTerms% "12639 1;12640 -1;26771 -1;32302 -1;38169 -1;43904 -1;28839 -1;35338 -1;38591 -1;44016 -1;31444 -1;38862 -1;39227 -1;44210 -1;33651 -1;39418 -1;40455 -1;44278 -1;38891 -1;41031 -1;45139 -1;45195 -1;41059 -1;41622 -1;45308 -1;45368 -1;45170 -1;45341 -1;45439 -1;45524 -1;45254 -1;45401 -1;45552 -1;45608 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12640 B14784.155;26771 B14784.218;32302 B14784.172;38169 B14784.196;43904 B14784.173;28839 B14784.208;35338 B14784.174;38591 B14784.197;44016 B14784.175;31444 B14784.214;38862 B14784.176;39227 B14784.198;44210 B14784.177;33651 B14784.209;39418 B14784.178;40455 B14784.199;44278 B14784.179;38891 B14784.217;41031 B14784.180;45139 B14784.200;45195 B14784.181;41059 B14784.210;41622 B14784.182;45308 B14784.201;45368 B14784.183;45170 B14784.215;45341 B14784.184;45439 B14784.202;45524 B14784.185;45254 B14784.211;45401 B14784.186;45552 B14784.203;45608 B14784.187"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12646 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-922835) 67108864, degreeTerms% "12646 1;12649 -1;22281 -1;23737 -1;25392 -1;32786 -2;28388 -1;33250 -1;38760 -1;28786 -1;33596 -1;35292 -2;39358 -2;38555 -1;40428 -1;43982 -2;44239 -2;32276 -1;43873 -1;38839 -1;44186 -1;40992 -1;45196 -1;41588 -1;45369 -2;45309 -1;45525 -1;45609 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12649 B14784.229;22281 B14784.156;23737 B14784.157;25392 B14784.158;32786 B14784.159;28388 B14784.160;33250 B14784.161;32786 B14784.162;38760 B14784.163;28786 B14784.164;33596 B14784.165;35292 B14784.166;39358 B14784.167;38555 B14784.168;40428 B14784.169;43982 B14784.170;44239 B14784.171;32276 B14784.172;43873 B14784.173;35292 B14784.174;43982 B14784.175;38839 B14784.219;44186 B14784.220;39358 B14784.178;44239 B14784.179;40992 B14784.180;45196 B14784.181;41588 B14784.182;45369 B14784.183;45309 B14784.221;45525 B14784.185;45369 B14784.222;45609 B14784.187"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12646 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-260747) 16777216, degreeTerms% "12646 1;12648 -1;22788 -1;23737 -1;28388 -1;32786 -1;29035 -1;33250 -2;38760 -1;31445 -1;33596 -1;38839 -1;39358 -1;39239 -2;40428 -2;44186 -2;44239 -2;38162 -1;43873 -1;38555 -1;43982 -1;45128 -1;45196 -1;45309 -1;45369 -1;45440 -1;45525 -2;45609 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12648 B14784.229;22788 B14784.188;23737 B14784.157;28388 B14784.189;32786 B14784.159;29035 B14784.190;33250 B14784.161;33250 B14784.191;38760 B14784.163;31445 B14784.192;33596 B14784.165;38839 B14784.193;39358 B14784.167;39239 B14784.194;40428 B14784.169;44186 B14784.195;44239 B14784.171;38162 B14784.223;43873 B14784.173;38555 B14784.197;43982 B14784.175;39239 B14784.198;44186 B14784.220;40428 B14784.199;44239 B14784.179;45128 B14784.224;45196 B14784.181;45309 B14784.201;45369 B14784.183;45440 B14784.202;45525 B14784.185;45525 B14784.203;45609 B14784.187"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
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

end EN.Certificate.ReplayDegreeRows.Rows14912
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14928

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12646 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-922835) 67108864, degreeTerms% "12646 1;12649 -1;22281 -1;25392 -1;28388 -1;32786 -2;23737 -1;33250 -1;38760 -1;32276 -1;35292 -2;38839 -1;39358 -2;43873 -1;43982 -2;44186 -1;44239 -2;28786 -1;38555 -1;33596 -1;40428 -1;40992 -1;41588 -1;45309 -1;45369 -2;45196 -1;45525 -1;45609 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12649 B14784.229;22281 B14784.156;23737 B14784.157;25392 B14784.158;32786 B14784.159;28388 B14784.160;33250 B14784.161;32786 B14784.162;38760 B14784.163;28786 B14784.164;33596 B14784.165;35292 B14784.166;39358 B14784.167;38555 B14784.168;40428 B14784.169;43982 B14784.170;44239 B14784.171;32276 B14784.172;43873 B14784.173;35292 B14784.174;43982 B14784.175;38839 B14784.219;44186 B14784.220;39358 B14784.178;44239 B14784.179;40992 B14784.180;45196 B14784.181;41588 B14784.182;45369 B14784.183;45309 B14784.221;45525 B14784.185;45369 B14784.222;45609 B14784.187"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12646 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-260747) 16777216, degreeTerms% "12646 1;12648 -1;22788 -1;28388 -1;29035 -1;33250 -2;23737 -1;32786 -1;38760 -1;38162 -1;38555 -1;39239 -2;40428 -2;43873 -1;43982 -1;44186 -2;44239 -2;31445 -1;38839 -1;33596 -1;39358 -1;45128 -1;45309 -1;45440 -1;45525 -2;45196 -1;45369 -1;45609 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12648 B14784.229;22788 B14784.188;23737 B14784.157;28388 B14784.189;32786 B14784.159;29035 B14784.190;33250 B14784.161;33250 B14784.191;38760 B14784.163;31445 B14784.192;33596 B14784.165;38839 B14784.193;39358 B14784.167;39239 B14784.194;40428 B14784.169;44186 B14784.195;44239 B14784.171;38162 B14784.223;43873 B14784.173;38555 B14784.197;43982 B14784.175;39239 B14784.198;44186 B14784.220;40428 B14784.199;44239 B14784.179;45128 B14784.224;45196 B14784.181;45309 B14784.201;45369 B14784.183;45440 B14784.202;45525 B14784.185;45525 B14784.203;45609 B14784.187"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12646 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-714459) 67108864, degreeTerms% "12646 1;12647 -1;26752 -1;28786 -1;31445 -1;33596 -1;32276 -1;35292 -1;38839 -1;39358 -1;38162 -1;38555 -1;39239 -1;40428 -1;43873 -1;43982 -1;44186 -1;44239 -1;38902 -1;40992 -2;45128 -2;45196 -2;41588 -1;45309 -2;45369 -2;45440 -1;45525 -2;45609 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12647 B14784.229;26752 B14784.216;28786 B14784.164;31445 B14784.192;33596 B14784.165;32276 B14784.206;35292 B14784.166;38839 B14784.193;39358 B14784.167;38162 B14784.213;38555 B14784.168;39239 B14784.194;40428 B14784.169;43873 B14784.207;43982 B14784.170;44186 B14784.195;44239 B14784.171;38902 B14784.217;40992 B14784.180;45128 B14784.224;45196 B14784.181;40992 B14784.210;41588 B14784.182;45309 B14784.201;45369 B14784.183;45128 B14784.215;45309 B14784.221;45440 B14784.202;45525 B14784.185;45196 B14784.211;45369 B14784.222;45525 B14784.203;45609 B14784.187"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12646 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-714459) 67108864, degreeTerms% "12646 1;12647 -1;26752 -1;32276 -1;38162 -1;43873 -1;28786 -1;35292 -1;38555 -1;43982 -1;31445 -1;38839 -1;39239 -1;44186 -1;33596 -1;39358 -1;40428 -1;44239 -1;38902 -1;40992 -2;45128 -2;45196 -2;41588 -1;45309 -2;45369 -2;45440 -1;45525 -2;45609 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12647 B14784.229;26752 B14784.216;28786 B14784.164;31445 B14784.192;33596 B14784.165;32276 B14784.206;35292 B14784.166;38839 B14784.193;39358 B14784.167;38162 B14784.213;38555 B14784.168;39239 B14784.194;40428 B14784.169;43873 B14784.207;43982 B14784.170;44186 B14784.195;44239 B14784.171;38902 B14784.217;40992 B14784.180;45128 B14784.224;45196 B14784.181;40992 B14784.210;41588 B14784.182;45309 B14784.201;45369 B14784.183;45128 B14784.215;45309 B14784.221;45440 B14784.202;45525 B14784.185;45196 B14784.211;45369 B14784.222;45525 B14784.203;45609 B14784.187"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12650 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1934855) 67108864, degreeTerms% "12650 1;12656 -1;22282 -1;23738 -1;25394 -1;32787 -1;28369 -1;33240 -1;32790 -1;38761 -1;28787 -1;33597 -1;35295 -1;39360 -1;38545 -1;40421 -1;43983 -1;44241 -1;32277 -1;43876 -1;35297 -1;43985 -1;38842 -1;44189 -1;39362 -1;44243 -1;40996 -1;45197 -1;41592 -1;45370 -1;45315 -1;45526 -1;45375 -1;45610 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12656 B14784.155;22282 B14784.156;23738 B14784.157;25394 B14784.158;32787 B14784.159;28369 B14784.160;33240 B14784.161;32790 B14784.162;38761 B14784.163;28787 B14784.164;33597 B14784.165;35295 B14784.166;39360 B14784.167;38545 B14784.168;40421 B14784.169;43983 B14784.170;44241 B14784.171;32277 B14784.172;43876 B14784.173;35297 B14784.174;43985 B14784.175;38842 B14784.219;44189 B14784.220;39362 B14784.178;44243 B14784.179;40996 B14784.180;45197 B14784.181;41592 B14784.182;45370 B14784.183;45315 B14784.221;45526 B14784.185;45375 B14784.222;45610 B14784.187"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12650 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-914027) 33554432, degreeTerms% "12650 1;12655 -1;22789 -1;23738 -1;28394 -1;32787 -1;29020 -1;33240 -1;33253 -1;38761 -1;31446 -1;33597 -1;38840 -1;39360 -1;39232 -1;40421 -1;44187 -1;44241 -1;38164 -1;43876 -1;38558 -1;43985 -1;39205 -1;44189 -1;40431 -1;44243 -1;45131 -1;45197 -1;45310 -1;45370 -1;45441 -1;45526 -1;45528 -1;45610 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12655 B14784.155;22789 B14784.188;23738 B14784.157;28394 B14784.189;32787 B14784.159;29020 B14784.231;33240 B14784.161;33253 B14784.191;38761 B14784.163;31446 B14784.192;33597 B14784.165;38840 B14784.193;39360 B14784.167;39232 B14784.194;40421 B14784.169;44187 B14784.195;44241 B14784.171;38164 B14784.223;43876 B14784.173;38558 B14784.197;43985 B14784.175;39205 B14784.198;44189 B14784.220;40431 B14784.199;44243 B14784.179;45131 B14784.224;45197 B14784.181;45310 B14784.201;45370 B14784.183;45441 B14784.202;45526 B14784.185;45528 B14784.203;45610 B14784.187"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12650 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1560703) 67108864, degreeTerms% "12650 1;12654 -1;22285 -1;25394 -1;28394 -1;32787 -1;23740 -1;32790 -1;33253 -1;38761 -1;32284 -1;35295 -1;38840 -1;39360 -1;43874 -1;43983 -1;44187 -1;44241 -1;28793 -1;35297 -1;38558 -1;43985 -1;33600 -1;39362 -1;40431 -1;44243 -1;40998 -1;41592 -1;45310 -1;45370 -1;45202 -1;45375 -1;45528 -1;45610 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12654 B14784.155;22285 B14784.204;25394 B14784.158;28394 B14784.189;32787 B14784.159;23740 B14784.205;32790 B14784.162;33253 B14784.191;38761 B14784.163;32284 B14784.206;35295 B14784.166;38840 B14784.193;39360 B14784.167;43874 B14784.207;43983 B14784.170;44187 B14784.195;44241 B14784.171;28793 B14784.208;35297 B14784.174;38558 B14784.197;43985 B14784.175;33600 B14784.209;39362 B14784.178;40431 B14784.199;44243 B14784.179;40998 B14784.210;41592 B14784.182;45310 B14784.201;45370 B14784.183;45202 B14784.211;45375 B14784.222;45528 B14784.203;45610 B14784.187"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12650 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1971601) 67108864, degreeTerms% "12650 1;12653 -1;22767 -1;28369 -1;29020 -1;33240 -1;23740 -1;32790 -1;33253 -1;38761 -1;38158 -1;38545 -1;39232 -1;40421 -1;43874 -1;43983 -1;44187 -1;44241 -1;31421 -1;38842 -1;39205 -1;44189 -1;33600 -1;39362 -1;40431 -1;44243 -1;45135 -1;45315 -1;45441 -1;45526 -1;45202 -1;45375 -1;45528 -1;45610 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12653 B14784.155;22767 B14784.212;28369 B14784.160;29020 B14784.231;33240 B14784.161;23740 B14784.205;32790 B14784.162;33253 B14784.191;38761 B14784.163;38158 B14784.213;38545 B14784.168;39232 B14784.194;40421 B14784.169;43874 B14784.207;43983 B14784.170;44187 B14784.195;44241 B14784.171;31421 B14784.214;38842 B14784.219;39205 B14784.198;44189 B14784.220;33600 B14784.209;39362 B14784.178;40431 B14784.199;44243 B14784.179;45135 B14784.215;45315 B14784.221;45441 B14784.202;45526 B14784.185;45202 B14784.211;45375 B14784.222;45528 B14784.203;45610 B14784.187"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12650 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1849137) 67108864, degreeTerms% "12650 1;12652 -1;26753 -1;28787 -1;31446 -1;33597 -1;32284 -1;35295 -1;38840 -1;39360 -1;38158 -1;38545 -1;39232 -1;40421 -1;43874 -1;43983 -1;44187 -1;44241 -1;38904 -1;40996 -1;45131 -1;45197 -1;40998 -1;41592 -1;45310 -1;45370 -1;45135 -1;45315 -1;45441 -1;45526 -1;45202 -1;45375 -1;45528 -1;45610 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12652 B14784.155;26753 B14784.216;28787 B14784.164;31446 B14784.192;33597 B14784.165;32284 B14784.206;35295 B14784.166;38840 B14784.193;39360 B14784.167;38158 B14784.213;38545 B14784.168;39232 B14784.194;40421 B14784.169;43874 B14784.207;43983 B14784.170;44187 B14784.195;44241 B14784.171;38904 B14784.217;40996 B14784.180;45131 B14784.224;45197 B14784.181;40998 B14784.210;41592 B14784.182;45310 B14784.201;45370 B14784.183;45135 B14784.215;45315 B14784.221;45441 B14784.202;45526 B14784.185;45202 B14784.211;45375 B14784.222;45528 B14784.203;45610 B14784.187"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12650 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2625865) 67108864, degreeTerms% "12650 1;12651 -1;26755 -1;32277 -1;38164 -1;43876 -1;28793 -1;35297 -1;38558 -1;43985 -1;31421 -1;38842 -1;39205 -1;44189 -1;33600 -1;39362 -1;40431 -1;44243 -1;38904 -1;40996 -1;45131 -1;45197 -1;40998 -1;41592 -1;45310 -1;45370 -1;45135 -1;45315 -1;45441 -1;45526 -1;45202 -1;45375 -1;45528 -1;45610 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12651 B14784.155;26755 B14784.218;32277 B14784.172;38164 B14784.223;43876 B14784.173;28793 B14784.208;35297 B14784.174;38558 B14784.197;43985 B14784.175;31421 B14784.214;38842 B14784.219;39205 B14784.198;44189 B14784.220;33600 B14784.209;39362 B14784.178;40431 B14784.199;44243 B14784.179;38904 B14784.217;40996 B14784.180;45131 B14784.224;45197 B14784.181;40998 B14784.210;41592 B14784.182;45310 B14784.201;45370 B14784.183;45135 B14784.215;45315 B14784.221;45441 B14784.202;45526 B14784.185;45202 B14784.211;45375 B14784.222;45528 B14784.203;45610 B14784.187"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12657 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-865989) 67108864, degreeTerms% "12657 1;12663 -1;22283 -1;23739 -1;25395 -1;32789 -1;28389 -1;33252 -1;32794 -1;38763 -1;28788 -1;33599 -1;35294 -1;39361 -1;38557 -1;40430 -1;43984 -1;44242 -1;32266 -1;43879 -1;35296 -1;43988 -1;38845 -1;44194 -1;39365 -1;44248 -1;40993 -1;45198 -1;41589 -1;45371 -1;45317 -1;45527 -1;45377 -1;45611 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12663 B14784.155;22283 B14784.156;23739 B14784.157;25395 B14784.158;32789 B14784.159;28389 B14784.160;33252 B14784.161;32794 B14784.162;38763 B14784.163;28788 B14784.164;33599 B14784.165;35294 B14784.166;39361 B14784.167;38557 B14784.168;40430 B14784.169;43984 B14784.170;44242 B14784.171;32266 B14784.172;43879 B14784.173;35296 B14784.174;43988 B14784.175;38845 B14784.219;44194 B14784.220;39365 B14784.178;44248 B14784.179;40993 B14784.180;45198 B14784.181;41589 B14784.182;45371 B14784.183;45317 B14784.221;45527 B14784.185;45377 B14784.222;45611 B14784.187"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12657 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-288595) 33554432, degreeTerms% "12657 1;12662 -1;22790 -1;23739 -1;28396 -1;32789 -1;29036 -1;33252 -1;33259 -1;38763 -1;31447 -1;33599 -1;38841 -1;39361 -1;39240 -1;40430 -1;44188 -1;44242 -1;38168 -1;43879 -1;38563 -1;43988 -1;39244 -1;44194 -1;40437 -1;44248 -1;45130 -1;45198 -1;45311 -1;45371 -1;45442 -1;45527 -1;45531 -1;45611 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12662 B14784.155;22790 B14784.188;23739 B14784.157;28396 B14784.189;32789 B14784.159;29036 B14784.190;33252 B14784.161;33259 B14784.191;38763 B14784.163;31447 B14784.192;33599 B14784.165;38841 B14784.193;39361 B14784.167;39240 B14784.194;40430 B14784.169;44188 B14784.195;44242 B14784.171;38168 B14784.223;43879 B14784.173;38563 B14784.197;43988 B14784.175;39244 B14784.198;44194 B14784.220;40437 B14784.199;44248 B14784.179;45130 B14784.224;45198 B14784.181;45311 B14784.201;45371 B14784.183;45442 B14784.202;45527 B14784.185;45531 B14784.203;45611 B14784.187"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12657 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-75679) 8388608, degreeTerms% "12657 1;12661 -1;22288 -1;25395 -1;28396 -1;32789 -1;23743 -1;32794 -1;33259 -1;38763 -1;32283 -1;35294 -1;38841 -1;39361 -1;43875 -1;43984 -1;44188 -1;44242 -1;28790 -1;35296 -1;38563 -1;43988 -1;33603 -1;39365 -1;40437 -1;44248 -1;40997 -1;41589 -1;45311 -1;45371 -1;45204 -1;45377 -1;45531 -1;45611 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12661 B14784.155;22288 B14784.204;25395 B14784.158;28396 B14784.189;32789 B14784.159;23743 B14784.205;32794 B14784.162;33259 B14784.191;38763 B14784.163;32283 B14784.206;35294 B14784.166;38841 B14784.193;39361 B14784.167;43875 B14784.207;43984 B14784.170;44188 B14784.195;44242 B14784.171;28790 B14784.208;35296 B14784.174;38563 B14784.197;43988 B14784.175;33603 B14784.209;39365 B14784.178;40437 B14784.199;44248 B14784.179;40997 B14784.210;41589 B14784.182;45311 B14784.201;45371 B14784.183;45204 B14784.211;45377 B14784.222;45531 B14784.203;45611 B14784.187"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12657 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-218493) 16777216, degreeTerms% "12657 1;12660 -1;22792 -1;28389 -1;29036 -1;33252 -1;23743 -1;32794 -1;33259 -1;38763 -1;38163 -1;38557 -1;39240 -1;40430 -1;43875 -1;43984 -1;44188 -1;44242 -1;31448 -1;38845 -1;39244 -1;44194 -1;33603 -1;39365 -1;40437 -1;44248 -1;45132 -1;45317 -1;45442 -1;45527 -1;45204 -1;45377 -1;45531 -1;45611 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12660 B14784.155;22792 B14784.212;28389 B14784.160;29036 B14784.190;33252 B14784.161;23743 B14784.205;32794 B14784.162;33259 B14784.191;38763 B14784.163;38163 B14784.213;38557 B14784.168;39240 B14784.194;40430 B14784.169;43875 B14784.207;43984 B14784.170;44188 B14784.195;44242 B14784.171;31448 B14784.214;38845 B14784.219;39244 B14784.198;44194 B14784.220;33603 B14784.209;39365 B14784.178;40437 B14784.199;44248 B14784.179;45132 B14784.215;45317 B14784.221;45442 B14784.202;45527 B14784.185;45204 B14784.211;45377 B14784.222;45531 B14784.203;45611 B14784.187"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12657 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-182451) 16777216, degreeTerms% "12657 1;12659 -1;26754 -1;28788 -1;31447 -1;33599 -1;32283 -1;35294 -1;38841 -1;39361 -1;38163 -1;38557 -1;39240 -1;40430 -1;43875 -1;43984 -1;44188 -1;44242 -1;38881 -1;40993 -1;45130 -1;45198 -1;40997 -1;41589 -1;45311 -1;45371 -1;45132 -1;45317 -1;45442 -1;45527 -1;45204 -1;45377 -1;45531 -1;45611 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12659 B14784.155;26754 B14784.216;28788 B14784.164;31447 B14784.192;33599 B14784.165;32283 B14784.206;35294 B14784.166;38841 B14784.193;39361 B14784.167;38163 B14784.213;38557 B14784.168;39240 B14784.194;40430 B14784.169;43875 B14784.207;43984 B14784.170;44188 B14784.195;44242 B14784.171;38881 B14784.225;40993 B14784.180;45130 B14784.224;45198 B14784.181;40997 B14784.210;41589 B14784.182;45311 B14784.201;45371 B14784.183;45132 B14784.215;45317 B14784.221;45442 B14784.202;45527 B14784.185;45204 B14784.211;45377 B14784.222;45531 B14784.203;45611 B14784.187"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12657 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-735977) 67108864, degreeTerms% "12657 1;12658 -1;26722 -1;32266 -1;38168 -1;43879 -1;28790 -1;35296 -1;38563 -1;43988 -1;31448 -1;38845 -1;39244 -1;44194 -1;33603 -1;39365 -1;40437 -1;44248 -1;38881 -1;40993 -1;45130 -1;45198 -1;40997 -1;41589 -1;45311 -1;45371 -1;45132 -1;45317 -1;45442 -1;45527 -1;45204 -1;45377 -1;45531 -1;45611 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12658 B14784.155;26722 B14784.218;32266 B14784.172;38168 B14784.223;43879 B14784.173;28790 B14784.208;35296 B14784.174;38563 B14784.197;43988 B14784.175;31448 B14784.214;38845 B14784.219;39244 B14784.198;44194 B14784.220;33603 B14784.209;39365 B14784.178;40437 B14784.199;44248 B14784.179;38881 B14784.225;40993 B14784.180;45130 B14784.224;45198 B14784.181;40997 B14784.210;41589 B14784.182;45311 B14784.201;45371 B14784.183;45132 B14784.215;45317 B14784.221;45442 B14784.202;45527 B14784.185;45204 B14784.211;45377 B14784.222;45531 B14784.203;45611 B14784.187"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 5 row15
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

end EN.Certificate.ReplayDegreeRows.Rows14928
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14944

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12664 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-362961) 33554432, degreeTerms% "12664 1;12670 -1;22286 -1;23741 -1;25397 -1;32792 -1;28395 -1;33255 -1;32796 -1;38765 -1;28794 -1;33602 -1;35300 -1;39364 -1;38559 -1;40433 -1;43986 -1;44245 -1;32280 -1;43880 -1;35299 -1;43990 -1;38849 -1;44197 -1;39369 -1;44251 -1;41003 -1;45203 -1;41594 -1;45376 -1;45319 -1;45529 -1;45379 -1;45612 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12670 B14784.155;22286 B14784.156;23741 B14784.157;25397 B14784.158;32792 B14784.159;28395 B14784.160;33255 B14784.161;32796 B14784.162;38765 B14784.163;28794 B14784.164;33602 B14784.165;35300 B14784.166;39364 B14784.167;38559 B14784.168;40433 B14784.169;43986 B14784.170;44245 B14784.171;32280 B14784.172;43880 B14784.173;35299 B14784.174;43990 B14784.175;38849 B14784.219;44197 B14784.220;39369 B14784.178;44251 B14784.179;41003 B14784.180;45203 B14784.181;41594 B14784.230;45376 B14784.183;45319 B14784.221;45529 B14784.185;45379 B14784.222;45612 B14784.187"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12664 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-802109) 33554432, degreeTerms% "12664 1;12669 -1;22775 -1;23741 -1;28392 -1;32792 -1;29027 -1;33255 -1;33257 -1;38765 -1;31438 -1;33602 -1;38844 -1;39364 -1;39224 -1;40433 -1;44191 -1;44245 -1;38153 -1;43880 -1;38560 -1;43990 -1;39241 -1;44197 -1;40434 -1;44251 -1;45138 -1;45203 -1;45316 -1;45376 -1;45443 -1;45529 -1;45532 -1;45612 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12669 B14784.155;22775 B14784.188;23741 B14784.157;28392 B14784.189;32792 B14784.159;29027 B14784.190;33255 B14784.161;33257 B14784.191;38765 B14784.163;31438 B14784.192;33602 B14784.165;38844 B14784.193;39364 B14784.167;39224 B14784.194;40433 B14784.169;44191 B14784.195;44245 B14784.171;38153 B14784.196;43880 B14784.173;38560 B14784.197;43990 B14784.175;39241 B14784.198;44197 B14784.220;40434 B14784.199;44251 B14784.179;45138 B14784.224;45203 B14784.181;45316 B14784.201;45376 B14784.183;45443 B14784.202;45529 B14784.185;45532 B14784.203;45612 B14784.187"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12664 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-141213) 8388608, degreeTerms% "12664 1;12668 -1;22289 -1;25397 -1;28392 -1;32792 -1;23744 -1;32796 -1;33257 -1;38765 -1;32285 -1;35300 -1;38844 -1;39364 -1;43877 -1;43986 -1;44191 -1;44245 -1;28791 -1;35299 -1;38560 -1;43990 -1;33604 -1;39369 -1;40434 -1;44251 -1;41001 -1;41594 -1;45316 -1;45376 -1;45206 -1;45379 -1;45532 -1;45612 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12668 B14784.155;22289 B14784.204;25397 B14784.158;28392 B14784.189;32792 B14784.159;23744 B14784.205;32796 B14784.162;33257 B14784.191;38765 B14784.163;32285 B14784.206;35300 B14784.166;38844 B14784.193;39364 B14784.167;43877 B14784.207;43986 B14784.170;44191 B14784.195;44245 B14784.171;28791 B14784.208;35299 B14784.174;38560 B14784.197;43990 B14784.175;33604 B14784.209;39369 B14784.178;40434 B14784.199;44251 B14784.179;41001 B14784.210;41594 B14784.230;45316 B14784.201;45376 B14784.183;45206 B14784.211;45379 B14784.222;45532 B14784.203;45612 B14784.187"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12664 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1162743) 67108864, degreeTerms% "12664 1;12667 -1;22793 -1;28395 -1;29027 -1;33255 -1;23744 -1;32796 -1;33257 -1;38765 -1;38165 -1;38559 -1;39224 -1;40433 -1;43877 -1;43986 -1;44191 -1;44245 -1;31449 -1;38849 -1;39241 -1;44197 -1;33604 -1;39369 -1;40434 -1;44251 -1;45134 -1;45319 -1;45443 -1;45529 -1;45206 -1;45379 -1;45532 -1;45612 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12667 B14784.155;22793 B14784.212;28395 B14784.160;29027 B14784.190;33255 B14784.161;23744 B14784.205;32796 B14784.162;33257 B14784.191;38765 B14784.163;38165 B14784.213;38559 B14784.168;39224 B14784.194;40433 B14784.169;43877 B14784.207;43986 B14784.170;44191 B14784.195;44245 B14784.171;31449 B14784.214;38849 B14784.219;39241 B14784.198;44197 B14784.220;33604 B14784.209;39369 B14784.178;40434 B14784.199;44251 B14784.179;45134 B14784.215;45319 B14784.221;45443 B14784.202;45529 B14784.185;45206 B14784.211;45379 B14784.222;45532 B14784.203;45612 B14784.187"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12664 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-748969) 67108864, degreeTerms% "12664 1;12666 -1;26756 -1;28794 -1;31438 -1;33602 -1;32285 -1;35300 -1;38844 -1;39364 -1;38165 -1;38559 -1;39224 -1;40433 -1;43877 -1;43986 -1;44191 -1;44245 -1;38890 -1;41003 -1;45138 -1;45203 -1;41001 -1;41594 -1;45316 -1;45376 -1;45134 -1;45319 -1;45443 -1;45529 -1;45206 -1;45379 -1;45532 -1;45612 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12666 B14784.155;26756 B14784.216;28794 B14784.164;31438 B14784.192;33602 B14784.165;32285 B14784.206;35300 B14784.166;38844 B14784.193;39364 B14784.167;38165 B14784.213;38559 B14784.168;39224 B14784.194;40433 B14784.169;43877 B14784.207;43986 B14784.170;44191 B14784.195;44245 B14784.171;38890 B14784.225;41003 B14784.180;45138 B14784.224;45203 B14784.181;41001 B14784.210;41594 B14784.230;45316 B14784.201;45376 B14784.183;45134 B14784.215;45319 B14784.221;45443 B14784.202;45529 B14784.185;45206 B14784.211;45379 B14784.222;45532 B14784.203;45612 B14784.187"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12664 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1535719) 67108864, degreeTerms% "12664 1;12665 -1;26731 -1;32280 -1;38153 -1;43880 -1;28791 -1;35299 -1;38560 -1;43990 -1;31449 -1;38849 -1;39241 -1;44197 -1;33604 -1;39369 -1;40434 -1;44251 -1;38890 -1;41003 -1;45138 -1;45203 -1;41001 -1;41594 -1;45316 -1;45376 -1;45134 -1;45319 -1;45443 -1;45529 -1;45206 -1;45379 -1;45532 -1;45612 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12665 B14784.155;26731 B14784.218;32280 B14784.172;38153 B14784.196;43880 B14784.173;28791 B14784.208;35299 B14784.174;38560 B14784.197;43990 B14784.175;31449 B14784.214;38849 B14784.219;39241 B14784.198;44197 B14784.220;33604 B14784.209;39369 B14784.178;40434 B14784.199;44251 B14784.179;38890 B14784.225;41003 B14784.180;45138 B14784.224;45203 B14784.181;41001 B14784.210;41594 B14784.230;45316 B14784.201;45376 B14784.183;45134 B14784.215;45319 B14784.221;45443 B14784.202;45529 B14784.185;45206 B14784.211;45379 B14784.222;45532 B14784.203;45612 B14784.187"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12671 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-17279) 2097152, degreeTerms% "12671 1;12677 -1;22290 -1;23745 -1;25408 -1;32797 -1;28367 -1;33239 -1;32824 -1;38766 -1;28796 -1;33607 -1;35316 -1;39381 -1;38544 -1;40420 -1;43991 -1;44252 -1;32286 -1;43897 -1;35330 -1;44009 -1;38839 -1;44186 -1;39400 -1;44267 -1;41034 -1;45207 -1;41625 -1;45380 -1;45336 -1;45533 -1;45396 -1;45613 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12677 B14784.155;22290 B14784.156;23745 B14784.157;25408 B14784.158;32797 B14784.159;28367 B14784.160;33239 B14784.161;32824 B14784.162;38766 B14784.163;28796 B14784.164;33607 B14784.165;35316 B14784.166;39381 B14784.167;38544 B14784.168;40420 B14784.169;43991 B14784.170;44252 B14784.171;32286 B14784.172;43897 B14784.173;35330 B14784.174;44009 B14784.175;38839 B14784.176;44186 B14784.177;39400 B14784.178;44267 B14784.179;41034 B14784.180;45207 B14784.181;41625 B14784.182;45380 B14784.183;45336 B14784.221;45533 B14784.185;45396 B14784.222;45613 B14784.187"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12671 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-498415) 67108864, degreeTerms% "12671 1;12676 -1;22794 -1;23745 -1;28427 -1;32797 -1;29014 -1;33239 -1;33277 -1;38766 -1;31452 -1;33607 -1;38850 -1;39381 -1;39231 -1;40420 -1;44198 -1;44252 -1;38176 -1;43897 -1;38582 -1;44009 -1;39201 -1;44186 -1;40445 -1;44267 -1;45140 -1;45207 -1;45320 -1;45380 -1;45444 -1;45533 -1;45546 -1;45613 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12676 B14784.155;22794 B14784.188;23745 B14784.157;28427 B14784.189;32797 B14784.159;29014 B14784.231;33239 B14784.161;33277 B14784.191;38766 B14784.163;31452 B14784.192;33607 B14784.165;38850 B14784.193;39381 B14784.167;39231 B14784.194;40420 B14784.169;44198 B14784.195;44252 B14784.171;38176 B14784.223;43897 B14784.173;38582 B14784.197;44009 B14784.175;39201 B14784.198;44186 B14784.177;40445 B14784.199;44267 B14784.179;45140 B14784.200;45207 B14784.181;45320 B14784.201;45380 B14784.183;45444 B14784.202;45533 B14784.185;45546 B14784.203;45613 B14784.187"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12671 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-731931) 67108864, degreeTerms% "12671 1;12675 -1;22311 -1;25408 -1;28427 -1;32797 -1;23760 -1;32824 -1;33277 -1;38766 -1;32328 -1;35316 -1;38850 -1;39381 -1;43882 -1;43991 -1;44198 -1;44252 -1;28835 -1;35330 -1;38582 -1;44009 -1;33634 -1;39400 -1;40445 -1;44267 -1;41049 -1;41625 -1;45320 -1;45380 -1;45247 -1;45396 -1;45546 -1;45613 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12675 B14784.155;22311 B14784.204;25408 B14784.158;28427 B14784.189;32797 B14784.159;23760 B14784.205;32824 B14784.162;33277 B14784.191;38766 B14784.163;32328 B14784.206;35316 B14784.166;38850 B14784.193;39381 B14784.167;43882 B14784.207;43991 B14784.170;44198 B14784.195;44252 B14784.171;28835 B14784.208;35330 B14784.174;38582 B14784.197;44009 B14784.175;33634 B14784.209;39400 B14784.178;40445 B14784.199;44267 B14784.179;41049 B14784.210;41625 B14784.182;45320 B14784.201;45380 B14784.183;45247 B14784.211;45396 B14784.222;45546 B14784.203;45613 B14784.187"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12671 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-459099) 67108864, degreeTerms% "12671 1;12674 -1;22764 -1;28367 -1;29014 -1;33239 -1;23760 -1;32824 -1;33277 -1;38766 -1;38157 -1;38544 -1;39231 -1;40420 -1;43882 -1;43991 -1;44198 -1;44252 -1;31418 -1;38839 -1;39201 -1;44186 -1;33634 -1;39400 -1;40445 -1;44267 -1;45167 -1;45336 -1;45444 -1;45533 -1;45247 -1;45396 -1;45546 -1;45613 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12674 B14784.155;22764 B14784.212;28367 B14784.160;29014 B14784.231;33239 B14784.161;23760 B14784.205;32824 B14784.162;33277 B14784.191;38766 B14784.163;38157 B14784.213;38544 B14784.168;39231 B14784.194;40420 B14784.169;43882 B14784.207;43991 B14784.170;44198 B14784.195;44252 B14784.171;31418 B14784.214;38839 B14784.176;39201 B14784.198;44186 B14784.177;33634 B14784.209;39400 B14784.178;40445 B14784.199;44267 B14784.179;45167 B14784.215;45336 B14784.221;45444 B14784.202;45533 B14784.185;45247 B14784.211;45396 B14784.222;45546 B14784.203;45613 B14784.187"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12671 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-151453) 16777216, degreeTerms% "12671 1;12673 -1;26758 -1;28796 -1;31452 -1;33607 -1;32328 -1;35316 -1;38850 -1;39381 -1;38157 -1;38544 -1;39231 -1;40420 -1;43882 -1;43991 -1;44198 -1;44252 -1;38909 -1;41034 -1;45140 -1;45207 -1;41049 -1;41625 -1;45320 -1;45380 -1;45167 -1;45336 -1;45444 -1;45533 -1;45247 -1;45396 -1;45546 -1;45613 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12673 B14784.155;26758 B14784.216;28796 B14784.164;31452 B14784.192;33607 B14784.165;32328 B14784.206;35316 B14784.166;38850 B14784.193;39381 B14784.167;38157 B14784.213;38544 B14784.168;39231 B14784.194;40420 B14784.169;43882 B14784.207;43991 B14784.170;44198 B14784.195;44252 B14784.171;38909 B14784.217;41034 B14784.180;45140 B14784.200;45207 B14784.181;41049 B14784.210;41625 B14784.182;45320 B14784.201;45380 B14784.183;45167 B14784.215;45336 B14784.221;45444 B14784.202;45533 B14784.185;45247 B14784.211;45396 B14784.222;45546 B14784.203;45613 B14784.187"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12671 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-29527) 4194304, degreeTerms% "12671 1;12672 -1;26767 -1;32286 -1;38176 -1;43897 -1;28835 -1;35330 -1;38582 -1;44009 -1;31418 -1;38839 -1;39201 -1;44186 -1;33634 -1;39400 -1;40445 -1;44267 -1;38909 -1;41034 -1;45140 -1;45207 -1;41049 -1;41625 -1;45320 -1;45380 -1;45167 -1;45336 -1;45444 -1;45533 -1;45247 -1;45396 -1;45546 -1;45613 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12672 B14784.155;26767 B14784.218;32286 B14784.172;38176 B14784.223;43897 B14784.173;28835 B14784.208;35330 B14784.174;38582 B14784.197;44009 B14784.175;31418 B14784.214;38839 B14784.176;39201 B14784.198;44186 B14784.177;33634 B14784.209;39400 B14784.178;40445 B14784.199;44267 B14784.179;38909 B14784.217;41034 B14784.180;45140 B14784.200;45207 B14784.181;41049 B14784.210;41625 B14784.182;45320 B14784.201;45380 B14784.183;45167 B14784.215;45336 B14784.221;45444 B14784.202;45533 B14784.185;45247 B14784.211;45396 B14784.222;45546 B14784.203;45613 B14784.187"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12678 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1004635) 67108864, degreeTerms% "12678 1;12684 -1;22291 -1;23746 -1;25409 -1;32799 -1;28370 -1;33242 -1;32828 -1;38768 -1;28797 -1;33609 -1;35310 -1;39382 -1;38547 -1;40422 -1;43993 -1;44253 -1;32267 -1;43900 -1;35326 -1;44012 -1;38845 -1;44194 -1;39403 -1;44272 -1;41007 -1;45208 -1;41598 -1;45381 -1;45338 -1;45534 -1;45398 -1;45614 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12684 B14784.155;22291 B14784.156;23746 B14784.157;25409 B14784.158;32799 B14784.159;28370 B14784.160;33242 B14784.161;32828 B14784.162;38768 B14784.163;28797 B14784.164;33609 B14784.165;35310 B14784.166;39382 B14784.167;38547 B14784.168;40422 B14784.169;43993 B14784.170;44253 B14784.171;32267 B14784.172;43900 B14784.173;35326 B14784.174;44012 B14784.175;38845 B14784.176;44194 B14784.177;39403 B14784.178;44272 B14784.179;41007 B14784.180;45208 B14784.181;41598 B14784.182;45381 B14784.183;45338 B14784.221;45534 B14784.185;45398 B14784.222;45614 B14784.187"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12678 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-396729) 33554432, degreeTerms% "12678 1;12683 -1;22795 -1;23746 -1;28429 -1;32799 -1;29022 -1;33242 -1;33283 -1;38768 -1;31453 -1;33609 -1;38851 -1;39382 -1;39233 -1;40422 -1;44199 -1;44253 -1;38178 -1;43900 -1;38587 -1;44012 -1;39210 -1;44194 -1;40451 -1;44272 -1;45141 -1;45208 -1;45321 -1;45381 -1;45445 -1;45534 -1;45549 -1;45614 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12683 B14784.155;22795 B14784.188;23746 B14784.157;28429 B14784.189;32799 B14784.159;29022 B14784.231;33242 B14784.161;33283 B14784.191;38768 B14784.163;31453 B14784.192;33609 B14784.165;38851 B14784.193;39382 B14784.167;39233 B14784.194;40422 B14784.169;44199 B14784.195;44253 B14784.171;38178 B14784.223;43900 B14784.173;38587 B14784.197;44012 B14784.175;39210 B14784.198;44194 B14784.177;40451 B14784.199;44272 B14784.179;45141 B14784.224;45208 B14784.181;45321 B14784.201;45381 B14784.183;45445 B14784.202;45534 B14784.185;45549 B14784.203;45614 B14784.187"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12678 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-660121) 33554432, degreeTerms% "12678 1;12682 -1;22314 -1;25409 -1;28429 -1;32799 -1;23763 -1;32828 -1;33283 -1;38768 -1;32326 -1;35310 -1;38851 -1;39382 -1;43883 -1;43993 -1;44199 -1;44253 -1;28823 -1;35326 -1;38587 -1;44012 -1;33637 -1;39403 -1;40451 -1;44272 -1;41043 -1;41598 -1;45321 -1;45381 -1;45249 -1;45398 -1;45549 -1;45614 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12682 B14784.155;22314 B14784.204;25409 B14784.158;28429 B14784.189;32799 B14784.159;23763 B14784.205;32828 B14784.162;33283 B14784.191;38768 B14784.163;32326 B14784.206;35310 B14784.166;38851 B14784.193;39382 B14784.167;43883 B14784.207;43993 B14784.170;44199 B14784.195;44253 B14784.171;28823 B14784.208;35326 B14784.174;38587 B14784.197;44012 B14784.175;33637 B14784.209;39403 B14784.178;40451 B14784.199;44272 B14784.179;41043 B14784.210;41598 B14784.182;45321 B14784.201;45381 B14784.183;45249 B14784.211;45398 B14784.222;45549 B14784.203;45614 B14784.187"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12678 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-303957) 33554432, degreeTerms% "12678 1;12681 -1;22771 -1;28370 -1;29022 -1;33242 -1;23763 -1;32828 -1;33283 -1;38768 -1;38159 -1;38547 -1;39233 -1;40422 -1;43883 -1;43993 -1;44199 -1;44253 -1;31424 -1;38845 -1;39210 -1;44194 -1;33637 -1;39403 -1;40451 -1;44272 -1;45153 -1;45338 -1;45445 -1;45534 -1;45249 -1;45398 -1;45549 -1;45614 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12681 B14784.155;22771 B14784.212;28370 B14784.160;29022 B14784.231;33242 B14784.161;23763 B14784.205;32828 B14784.162;33283 B14784.191;38768 B14784.163;38159 B14784.213;38547 B14784.168;39233 B14784.194;40422 B14784.169;43883 B14784.207;43993 B14784.170;44199 B14784.195;44253 B14784.171;31424 B14784.214;38845 B14784.176;39210 B14784.198;44194 B14784.177;33637 B14784.209;39403 B14784.178;40451 B14784.199;44272 B14784.179;45153 B14784.215;45338 B14784.221;45445 B14784.202;45534 B14784.185;45249 B14784.211;45398 B14784.222;45549 B14784.203;45614 B14784.187"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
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

end EN.Certificate.ReplayDegreeRows.Rows14944
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14960

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12678 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-358147) 33554432, degreeTerms% "12678 1;12680 -1;26759 -1;28797 -1;31453 -1;33609 -1;32326 -1;35310 -1;38851 -1;39382 -1;38159 -1;38547 -1;39233 -1;40422 -1;43883 -1;43993 -1;44199 -1;44253 -1;38884 -1;41007 -1;45141 -1;45208 -1;41043 -1;41598 -1;45321 -1;45381 -1;45153 -1;45338 -1;45445 -1;45534 -1;45249 -1;45398 -1;45549 -1;45614 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12680 B14784.155;26759 B14784.216;28797 B14784.164;31453 B14784.192;33609 B14784.165;32326 B14784.206;35310 B14784.166;38851 B14784.193;39382 B14784.167;38159 B14784.213;38547 B14784.168;39233 B14784.194;40422 B14784.169;43883 B14784.207;43993 B14784.170;44199 B14784.195;44253 B14784.171;38884 B14784.225;41007 B14784.180;45141 B14784.224;45208 B14784.181;41043 B14784.210;41598 B14784.182;45321 B14784.201;45381 B14784.183;45153 B14784.215;45338 B14784.221;45445 B14784.202;45534 B14784.185;45249 B14784.211;45398 B14784.222;45549 B14784.203;45614 B14784.187"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12678 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-619297) 67108864, degreeTerms% "12678 1;12679 -1;26725 -1;32267 -1;38178 -1;43900 -1;28823 -1;35326 -1;38587 -1;44012 -1;31424 -1;38845 -1;39210 -1;44194 -1;33637 -1;39403 -1;40451 -1;44272 -1;38884 -1;41007 -1;45141 -1;45208 -1;41043 -1;41598 -1;45321 -1;45381 -1;45153 -1;45338 -1;45445 -1;45534 -1;45249 -1;45398 -1;45549 -1;45614 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12679 B14784.155;26725 B14784.218;32267 B14784.172;38178 B14784.223;43900 B14784.173;28823 B14784.208;35326 B14784.174;38587 B14784.197;44012 B14784.175;31424 B14784.214;38845 B14784.176;39210 B14784.198;44194 B14784.177;33637 B14784.209;39403 B14784.178;40451 B14784.199;44272 B14784.179;38884 B14784.225;41007 B14784.180;45141 B14784.224;45208 B14784.181;41043 B14784.210;41598 B14784.182;45321 B14784.201;45381 B14784.183;45153 B14784.215;45338 B14784.221;45445 B14784.202;45534 B14784.185;45249 B14784.211;45398 B14784.222;45549 B14784.203;45614 B14784.187"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12685 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1974645) 67108864, degreeTerms% "12685 1;12688 -1;22293 -1;23747 -1;25411 -1;32800 -2;28375 -1;33243 -1;38769 -1;28802 -1;33610 -1;35319 -2;39383 -2;38548 -1;40423 -1;43994 -2;44254 -2;32293 -1;43884 -1;38843 -1;44190 -1;41036 -1;45212 -1;41626 -1;45384 -2;45324 -1;45535 -1;45615 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12688 B14784.229;22293 B14784.156;23747 B14784.157;25411 B14784.158;32800 B14784.159;28375 B14784.160;33243 B14784.161;32800 B14784.162;38769 B14784.163;28802 B14784.164;33610 B14784.165;35319 B14784.166;39383 B14784.167;38548 B14784.168;40423 B14784.169;43994 B14784.170;44254 B14784.171;32293 B14784.172;43884 B14784.173;35319 B14784.174;43994 B14784.175;38843 B14784.176;44190 B14784.177;39383 B14784.178;44254 B14784.179;41036 B14784.180;45212 B14784.181;41626 B14784.182;45384 B14784.183;45324 B14784.221;45535 B14784.185;45384 B14784.222;45615 B14784.187"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12685 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-779835) 16777216, degreeTerms% "12685 1;12687 -1;22768 -1;23747 -1;28375 -1;32800 -1;29017 -1;33243 -2;38769 -1;31422 -1;33610 -1;38843 -1;39383 -1;39204 -2;40423 -2;44190 -2;44254 -2;38160 -1;43884 -1;38548 -1;43994 -1;45145 -1;45212 -1;45324 -1;45384 -1;45446 -1;45535 -2;45615 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12687 B14784.229;22768 B14784.188;23747 B14784.157;28375 B14784.189;32800 B14784.159;29017 B14784.190;33243 B14784.161;33243 B14784.191;38769 B14784.163;31422 B14784.192;33610 B14784.165;38843 B14784.226;39383 B14784.167;39204 B14784.194;40423 B14784.169;44190 B14784.227;44254 B14784.171;38160 B14784.223;43884 B14784.173;38548 B14784.197;43994 B14784.175;39204 B14784.198;44190 B14784.177;40423 B14784.199;44254 B14784.179;45145 B14784.200;45212 B14784.181;45324 B14784.201;45384 B14784.183;45446 B14784.202;45535 B14784.185;45535 B14784.203;45615 B14784.187"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12685 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1974645) 67108864, degreeTerms% "12685 1;12688 -1;22293 -1;25411 -1;28375 -1;32800 -2;23747 -1;33243 -1;38769 -1;32293 -1;35319 -2;38843 -1;39383 -2;43884 -1;43994 -2;44190 -1;44254 -2;28802 -1;38548 -1;33610 -1;40423 -1;41036 -1;41626 -1;45324 -1;45384 -2;45212 -1;45535 -1;45615 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12688 B14784.229;22293 B14784.156;23747 B14784.157;25411 B14784.158;32800 B14784.159;28375 B14784.160;33243 B14784.161;32800 B14784.162;38769 B14784.163;28802 B14784.164;33610 B14784.165;35319 B14784.166;39383 B14784.167;38548 B14784.168;40423 B14784.169;43994 B14784.170;44254 B14784.171;32293 B14784.172;43884 B14784.173;35319 B14784.174;43994 B14784.175;38843 B14784.176;44190 B14784.177;39383 B14784.178;44254 B14784.179;41036 B14784.180;45212 B14784.181;41626 B14784.182;45384 B14784.183;45324 B14784.221;45535 B14784.185;45384 B14784.222;45615 B14784.187"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12685 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-779835) 16777216, degreeTerms% "12685 1;12687 -1;22768 -1;28375 -1;29017 -1;33243 -2;23747 -1;32800 -1;38769 -1;38160 -1;38548 -1;39204 -2;40423 -2;43884 -1;43994 -1;44190 -2;44254 -2;31422 -1;38843 -1;33610 -1;39383 -1;45145 -1;45324 -1;45446 -1;45535 -2;45212 -1;45384 -1;45615 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12687 B14784.229;22768 B14784.188;23747 B14784.157;28375 B14784.189;32800 B14784.159;29017 B14784.190;33243 B14784.161;33243 B14784.191;38769 B14784.163;31422 B14784.192;33610 B14784.165;38843 B14784.226;39383 B14784.167;39204 B14784.194;40423 B14784.169;44190 B14784.227;44254 B14784.171;38160 B14784.223;43884 B14784.173;38548 B14784.197;43994 B14784.175;39204 B14784.198;44190 B14784.177;40423 B14784.199;44254 B14784.179;45145 B14784.200;45212 B14784.181;45324 B14784.201;45384 B14784.183;45446 B14784.202;45535 B14784.185;45535 B14784.203;45615 B14784.187"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12685 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1782081) 33554432, degreeTerms% "12685 1;12686 -1;26760 -1;28802 -1;31422 -1;33610 -1;32293 -1;35319 -1;38843 -1;39383 -1;38160 -1;38548 -1;39204 -1;40423 -1;43884 -1;43994 -1;44190 -1;44254 -1;38910 -1;41036 -2;45145 -2;45212 -2;41626 -1;45324 -2;45384 -2;45446 -1;45535 -2;45615 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12686 B14784.229;26760 B14784.216;28802 B14784.164;31422 B14784.192;33610 B14784.165;32293 B14784.206;35319 B14784.166;38843 B14784.226;39383 B14784.167;38160 B14784.213;38548 B14784.168;39204 B14784.194;40423 B14784.169;43884 B14784.207;43994 B14784.170;44190 B14784.227;44254 B14784.171;38910 B14784.217;41036 B14784.180;45145 B14784.200;45212 B14784.181;41036 B14784.210;41626 B14784.182;45324 B14784.201;45384 B14784.183;45145 B14784.228;45324 B14784.221;45446 B14784.202;45535 B14784.185;45212 B14784.211;45384 B14784.222;45535 B14784.203;45615 B14784.187"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12685 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1782081) 33554432, degreeTerms% "12685 1;12686 -1;26760 -1;32293 -1;38160 -1;43884 -1;28802 -1;35319 -1;38548 -1;43994 -1;31422 -1;38843 -1;39204 -1;44190 -1;33610 -1;39383 -1;40423 -1;44254 -1;38910 -1;41036 -2;45145 -2;45212 -2;41626 -1;45324 -2;45384 -2;45446 -1;45535 -2;45615 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12686 B14784.229;26760 B14784.216;28802 B14784.164;31422 B14784.192;33610 B14784.165;32293 B14784.206;35319 B14784.166;38843 B14784.226;39383 B14784.167;38160 B14784.213;38548 B14784.168;39204 B14784.194;40423 B14784.169;43884 B14784.207;43994 B14784.170;44190 B14784.227;44254 B14784.171;38910 B14784.217;41036 B14784.180;45145 B14784.200;45212 B14784.181;41036 B14784.210;41626 B14784.182;45324 B14784.201;45384 B14784.183;45145 B14784.228;45324 B14784.221;45446 B14784.202;45535 B14784.185;45212 B14784.211;45384 B14784.222;45535 B14784.203;45615 B14784.187"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12689 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1378355) 67108864, degreeTerms% "12689 1;12695 -1;22294 -1;23748 -1;25414 -1;32802 -1;28376 -1;33245 -1;32830 -1;38771 -1;28803 -1;33612 -1;35324 -1;39385 -1;38549 -1;40424 -1;43995 -1;44255 -1;32289 -1;43901 -1;35332 -1;44014 -1;38848 -1;44196 -1;39407 -1;44275 -1;41041 -1;45213 -1;41630 -1;45385 -1;45339 -1;45536 -1;45399 -1;45616 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12695 B14784.155;22294 B14784.156;23748 B14784.157;25414 B14784.158;32802 B14784.159;28376 B14784.160;33245 B14784.161;32830 B14784.162;38771 B14784.163;28803 B14784.164;33612 B14784.165;35324 B14784.166;39385 B14784.167;38549 B14784.168;40424 B14784.169;43995 B14784.170;44255 B14784.171;32289 B14784.172;43901 B14784.173;35332 B14784.174;44014 B14784.175;38848 B14784.176;44196 B14784.177;39407 B14784.178;44275 B14784.179;41041 B14784.180;45213 B14784.181;41630 B14784.182;45385 B14784.183;45339 B14784.221;45536 B14784.185;45399 B14784.222;45616 B14784.187"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12689 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-398611) 16777216, degreeTerms% "12689 1;12694 -1;22776 -1;23748 -1;28420 -1;32802 -1;29018 -1;33245 -1;33281 -1;38771 -1;31439 -1;33612 -1;38853 -1;39385 -1;39223 -1;40424 -1;44201 -1;44255 -1;38155 -1;43901 -1;38584 -1;44014 -1;39207 -1;44196 -1;40448 -1;44275 -1;45146 -1;45213 -1;45325 -1;45385 -1;45447 -1;45536 -1;45550 -1;45616 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12694 B14784.155;22776 B14784.188;23748 B14784.157;28420 B14784.189;32802 B14784.159;29018 B14784.231;33245 B14784.161;33281 B14784.191;38771 B14784.163;31439 B14784.192;33612 B14784.165;38853 B14784.193;39385 B14784.167;39223 B14784.194;40424 B14784.169;44201 B14784.195;44255 B14784.171;38155 B14784.196;43901 B14784.173;38584 B14784.197;44014 B14784.175;39207 B14784.198;44196 B14784.177;40448 B14784.199;44275 B14784.179;45146 B14784.200;45213 B14784.181;45325 B14784.201;45385 B14784.183;45447 B14784.202;45536 B14784.185;45550 B14784.203;45616 B14784.187"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12689 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-595061) 16777216, degreeTerms% "12689 1;12693 -1;22315 -1;25414 -1;28420 -1;32802 -1;23764 -1;32830 -1;33281 -1;38771 -1;32329 -1;35324 -1;38853 -1;39385 -1;43885 -1;43995 -1;44201 -1;44255 -1;28828 -1;35332 -1;38584 -1;44014 -1;33638 -1;39407 -1;40448 -1;44275 -1;41052 -1;41630 -1;45325 -1;45385 -1;45251 -1;45399 -1;45550 -1;45616 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12693 B14784.155;22315 B14784.204;25414 B14784.158;28420 B14784.189;32802 B14784.159;23764 B14784.205;32830 B14784.162;33281 B14784.191;38771 B14784.163;32329 B14784.206;35324 B14784.166;38853 B14784.193;39385 B14784.167;43885 B14784.207;43995 B14784.170;44201 B14784.195;44255 B14784.171;28828 B14784.208;35332 B14784.174;38584 B14784.197;44014 B14784.175;33638 B14784.209;39407 B14784.178;40448 B14784.199;44275 B14784.179;41052 B14784.210;41630 B14784.182;45325 B14784.201;45385 B14784.183;45251 B14784.211;45399 B14784.222;45550 B14784.203;45616 B14784.187"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12689 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1658315) 67108864, degreeTerms% "12689 1;12692 -1;22772 -1;28376 -1;29018 -1;33245 -1;23764 -1;32830 -1;33281 -1;38771 -1;38161 -1;38549 -1;39223 -1;40424 -1;43885 -1;43995 -1;44201 -1;44255 -1;31425 -1;38848 -1;39207 -1;44196 -1;33638 -1;39407 -1;40448 -1;44275 -1;45163 -1;45339 -1;45447 -1;45536 -1;45251 -1;45399 -1;45550 -1;45616 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12692 B14784.155;22772 B14784.212;28376 B14784.160;29018 B14784.231;33245 B14784.161;23764 B14784.205;32830 B14784.162;33281 B14784.191;38771 B14784.163;38161 B14784.213;38549 B14784.168;39223 B14784.194;40424 B14784.169;43885 B14784.207;43995 B14784.170;44201 B14784.195;44255 B14784.171;31425 B14784.214;38848 B14784.176;39207 B14784.198;44196 B14784.177;33638 B14784.209;39407 B14784.178;40448 B14784.199;44275 B14784.179;45163 B14784.215;45339 B14784.221;45447 B14784.202;45536 B14784.185;45251 B14784.211;45399 B14784.222;45550 B14784.203;45616 B14784.187"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12689 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1083939) 67108864, degreeTerms% "12689 1;12691 -1;26761 -1;28803 -1;31439 -1;33612 -1;32329 -1;35324 -1;38853 -1;39385 -1;38161 -1;38549 -1;39223 -1;40424 -1;43885 -1;43995 -1;44201 -1;44255 -1;38893 -1;41041 -1;45146 -1;45213 -1;41052 -1;41630 -1;45325 -1;45385 -1;45163 -1;45339 -1;45447 -1;45536 -1;45251 -1;45399 -1;45550 -1;45616 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12691 B14784.155;26761 B14784.216;28803 B14784.164;31439 B14784.192;33612 B14784.165;32329 B14784.206;35324 B14784.166;38853 B14784.193;39385 B14784.167;38161 B14784.213;38549 B14784.168;39223 B14784.194;40424 B14784.169;43885 B14784.207;43995 B14784.170;44201 B14784.195;44255 B14784.171;38893 B14784.225;41041 B14784.180;45146 B14784.200;45213 B14784.181;41052 B14784.210;41630 B14784.182;45325 B14784.201;45385 B14784.183;45163 B14784.215;45339 B14784.221;45447 B14784.202;45536 B14784.185;45251 B14784.211;45399 B14784.222;45550 B14784.203;45616 B14784.187"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12689 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3929589) 67108864, degreeTerms% "12689 1;12690 -1;26734 -1;32289 -1;38155 -1;43901 -1;28828 -1;35332 -1;38584 -1;44014 -1;31425 -1;38848 -1;39207 -1;44196 -1;33638 -1;39407 -1;40448 -1;44275 -1;38893 -1;41041 -1;45146 -1;45213 -1;41052 -1;41630 -1;45325 -1;45385 -1;45163 -1;45339 -1;45447 -1;45536 -1;45251 -1;45399 -1;45550 -1;45616 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12690 B14784.155;26734 B14784.218;32289 B14784.172;38155 B14784.196;43901 B14784.173;28828 B14784.208;35332 B14784.174;38584 B14784.197;44014 B14784.175;31425 B14784.214;38848 B14784.176;39207 B14784.198;44196 B14784.177;33638 B14784.209;39407 B14784.178;40448 B14784.199;44275 B14784.179;38893 B14784.225;41041 B14784.180;45146 B14784.200;45213 B14784.181;41052 B14784.210;41630 B14784.182;45325 B14784.201;45385 B14784.183;45163 B14784.215;45339 B14784.221;45447 B14784.202;45536 B14784.185;45251 B14784.211;45399 B14784.222;45550 B14784.203;45616 B14784.187"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12696 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-173463) 4194304, degreeTerms% "12696 1;12702 -1;22296 -1;23750 -1;25412 -1;32804 -1;28377 -1;33249 -1;32817 -1;38773 -1;28799 -1;33613 -1;35318 -1;39386 -1;38553 -1;40427 -1;43998 -1;44258 -1;32292 -1;43891 -1;35312 -1;44003 -1;38844 -1;44191 -1;39392 -1;44261 -1;41035 -1;45214 -1;41601 -1;45386 -1;45331 -1;45538 -1;45391 -1;45617 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12702 B14784.155;22296 B14784.156;23750 B14784.157;25412 B14784.158;32804 B14784.159;28377 B14784.160;33249 B14784.161;32817 B14784.162;38773 B14784.163;28799 B14784.164;33613 B14784.165;35318 B14784.166;39386 B14784.167;38553 B14784.168;40427 B14784.169;43998 B14784.170;44258 B14784.171;32292 B14784.172;43891 B14784.173;35312 B14784.174;44003 B14784.175;38844 B14784.176;44191 B14784.177;39392 B14784.178;44261 B14784.179;41035 B14784.180;45214 B14784.181;41601 B14784.230;45386 B14784.183;45331 B14784.221;45538 B14784.185;45391 B14784.222;45617 B14784.187"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12696 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2739667) 67108864, degreeTerms% "12696 1;12701 -1;22797 -1;23750 -1;28402 -1;32804 -1;29021 -1;33249 -1;33270 -1;38773 -1;31454 -1;33613 -1;38854 -1;39386 -1;39237 -1;40427 -1;44204 -1;44258 -1;38171 -1;43891 -1;38575 -1;44003 -1;39206 -1;44191 -1;40440 -1;44261 -1;45147 -1;45214 -1;45326 -1;45386 -1;45448 -1;45538 -1;45541 -1;45617 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12701 B14784.155;22797 B14784.188;23750 B14784.157;28402 B14784.189;32804 B14784.159;29021 B14784.231;33249 B14784.161;33270 B14784.191;38773 B14784.163;31454 B14784.192;33613 B14784.165;38854 B14784.193;39386 B14784.167;39237 B14784.194;40427 B14784.169;44204 B14784.195;44258 B14784.171;38171 B14784.223;43891 B14784.173;38575 B14784.197;44003 B14784.175;39206 B14784.198;44191 B14784.177;40440 B14784.199;44261 B14784.179;45147 B14784.200;45214 B14784.181;45326 B14784.201;45386 B14784.183;45448 B14784.202;45538 B14784.185;45541 B14784.203;45617 B14784.187"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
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

end EN.Certificate.ReplayDegreeRows.Rows14960
end
end
