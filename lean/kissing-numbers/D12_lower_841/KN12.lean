/-
Kissing Numbers table, Long Table (othermindset.com), item 12-lower: tau_12 >= 841.

The 841 vectors of k-nic/841_in_12D, commit eba37f0368f62828780d1f9d90315b367d2a612f, gram841_coordinates.txt,
SHA-256 995264fe8be616cc546f04ef542dbf4ef6effe9ba5dfa4ceec1aa7e069f476a9
(the coordinates of arXiv:2606.18984), each decimal read as an exact rational.

What is proved here (standard axioms only):
  * `KN12.tau12_ge_841`: there exist 841 non-zero vectors in EuclideanSpace R (Fin 12) whose distinct
    pairs make an angle of at least 60 degrees (pi / 3). Normalising them gives 841 unit vectors with
    pairwise inner products at most 1/2, a kissing configuration; tau_12 >= 841 then follows by the
    definition of the kissing number (not formalised here).
  * `KN12.file_vectors`: the vectors of that theorem are the file's rows: each is `fileVec u` for a row
    record u of `rows`, and its coordinate j is the integer p_j - m_j divided by 10^k, which the generator
    gen_kn12.py asserts equals the file's decimal exactly; `KN12.angle_file` gives the pair bound for them.
The kernel checks `basicOK` (KN12_Vecs) and every pair in 15 blocks (KN12_B00 .. KN12_B14, combined in
KN12_C0 and KN12_C1) by `decide +kernel`, in Nat arithmetic. A known bound, not a new one: this is an
exact, kernel-checked certificate of the published configuration.

Toolchain: leanprover/lean4:v4.35.0, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
-/
import Mathlib
import LongTable.KN12_C0
import LongTable.KN12_C1

namespace KN12

open InnerProductGeometry

theorem rows_all : rowsList.all R = true := by
  have h := all_drop_add rowsList R 0 266 part0 part1
  simpa using h

theorem pairwise_of_rows :
    ∀ l : List (V × Nat), (tailsFrom l).all R = true →
      l.Pairwise (fun a b => okP (dotP a.1 b.1) (dotM a.1 b.1) a.2 b.2 = true)
  | [], _ => List.Pairwise.nil
  | u :: us, h => by
    simp only [tailsFrom, List.all_cons, Bool.and_eq_true] at h
    refine List.Pairwise.cons ?_ (pairwise_of_rows us h.2)
    intro v hv
    have h1 := h.1
    simp only [R, List.all_eq_true] at h1
    exact h1 v hv

theorem rows_pairwise :
    rows.Pairwise (fun u v => okP (dotP u v) (dotM u v) (nrm u) (nrm v) = true) := by
  have h := pairwise_of_rows withN rows_all
  rw [withN, List.pairwise_map] at h
  exact h

theorem rows_basic : rows.length = 841 ∧ ∀ u ∈ rows, dotM u u = 0 ∧ 0 < dotP u u := by
  have hb := basicOK_true
  simp only [basicOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hb
  exact ⟨hb.1, fun u hu => hb.2 u hu⟩

/-- Coordinate j of a row record: p_j - m_j. -/
def cz (u : V) : Fin 12 → ℤ :=
  ![(u.p0 : ℤ) - u.m0, (u.p1 : ℤ) - u.m1, (u.p2 : ℤ) - u.m2, (u.p3 : ℤ) - u.m3,
    (u.p4 : ℤ) - u.m4, (u.p5 : ℤ) - u.m5, (u.p6 : ℤ) - u.m6, (u.p7 : ℤ) - u.m7,
    (u.p8 : ℤ) - u.m8, (u.p9 : ℤ) - u.m9, (u.p10 : ℤ) - u.m10, (u.p11 : ℤ) - u.m11]

/-- The integer row as a vector in R^12. -/
noncomputable def realize (u : V) : EuclideanSpace ℝ (Fin 12) :=
  WithLp.toLp 2 (fun i => ((cz u i : ℤ) : ℝ))

/-- The file's row: the integer row divided by 10^k. -/
noncomputable def fileVec (u : V) : EuclideanSpace ℝ (Fin 12) := ((10 : ℝ) ^ u.k)⁻¹ • realize u

theorem fileVec_apply (u : V) (i : Fin 12) : fileVec u i = (cz u i : ℝ) / 10 ^ u.k := by
  simp [fileVec, realize, div_eq_inv_mul]

theorem inner_realize (u v : V) :
    inner ℝ (realize u) (realize v) = (dotP u v : ℝ) - (dotM u v : ℝ) := by
  rw [PiLp.inner_apply]
  simp only [realize, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ, Fin.sum_univ_zero, cz,
    dotP, dotM]
  simp
  ring

theorem norm_sq_realize (u : V) (hu : dotM u u = 0) : ‖realize u‖ ^ 2 = (nrm u : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_realize, hu, nrm]
  simp

theorem realize_ne_zero (u : V) (hu : dotM u u = 0) (hp : 0 < dotP u u) : realize u ≠ 0 := by
  intro h
  have h2 := norm_sq_realize u hu
  rw [h, norm_zero] at h2
  have : (0 : ℝ) < (nrm u : ℝ) := by exact_mod_cast hp
  linarith [show (0 : ℝ) ^ 2 = 0 by norm_num]

/-- The integer test gives 2 <x, y> <= |x| |y| for the real vectors. -/
theorem two_inner_le (u v : V) (hu : dotM u u = 0) (hv : dotM v v = 0)
    (h : okP (dotP u v) (dotM u v) (nrm u) (nrm v) = true) :
    2 * inner ℝ (realize u) (realize v) ≤ ‖realize u‖ * ‖realize v‖ := by
  have hnu := norm_sq_realize u hu
  have hnv := norm_sq_realize v hv
  have hx := norm_nonneg (realize u)
  have hy := norm_nonneg (realize v)
  rw [inner_realize]
  by_cases hPM : dotP u v ≤ dotM u v
  · have : (dotP u v : ℝ) ≤ dotM u v := by exact_mod_cast hPM
    nlinarith [mul_nonneg hx hy]
  · have h2 : 4 * ((dotP u v - dotM u v) * (dotP u v - dotM u v)) ≤ nrm u * nrm v := by
      unfold okP at h
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      exact h.resolve_left hPM
    have hle : dotM u v ≤ dotP u v := Nat.le_of_not_le hPM
    have h3 : (4 : ℝ) * (((dotP u v : ℝ) - dotM u v) * ((dotP u v : ℝ) - dotM u v)) ≤
        (nrm u : ℝ) * nrm v := by
      have := (Nat.cast_le (α := ℝ)).mpr h2
      push_cast [Nat.cast_sub hle] at this
      linarith
    rw [← hnu, ← hnv] at h3
    have hprod : 0 ≤ ‖realize u‖ * ‖realize v‖ := mul_nonneg hx hy
    nlinarith [sq_nonneg (2 * ((dotP u v : ℝ) - dotM u v) - ‖realize u‖ * ‖realize v‖),
      sq_nonneg (2 * ((dotP u v : ℝ) - dotM u v) + ‖realize u‖ * ‖realize v‖)]

/-- For non-zero x, y: 2 <x, y> <= |x| |y| gives an angle of at least pi / 3. -/
theorem angle_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E)
    (hx : x ≠ 0) (hy : y ≠ 0) (h : 2 * inner ℝ x y ≤ ‖x‖ * ‖y‖) : Real.pi / 3 ≤ angle x y := by
  by_contra hlt
  replace hlt := lt_of_not_ge hlt
  have h0 := angle_nonneg x y
  have hcos : Real.cos (Real.pi / 3) < Real.cos (angle x y) :=
    Real.strictAntiOn_cos ⟨h0, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hlt
  rw [cos_angle, Real.cos_pi_div_three] at hcos
  have hpos : 0 < ‖x‖ * ‖y‖ := mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)
  rw [lt_div_iff₀ hpos] at hcos
  linarith

theorem scale_pos (u : V) : 0 < ((10 : ℝ) ^ u.k)⁻¹ := by positivity

theorem fileVec_ne_zero (u : V) (hu : u ∈ rows) : fileVec u ≠ 0 := by
  obtain ⟨h1, h2⟩ := rows_basic.2 u hu
  exact smul_ne_zero (ne_of_gt (scale_pos u)) (realize_ne_zero u h1 h2)

/-- The pair bound for two rows of the file, as real vectors (the lemma tying the theorem to the
vectors: `fileVec u` has coordinates `fileVec_apply`). -/
theorem angle_file (u v : V) (hu : u ∈ rows) (hv : v ∈ rows)
    (h : okP (dotP u v) (dotM u v) (nrm u) (nrm v) = true) :
    Real.pi / 3 ≤ angle (fileVec u) (fileVec v) := by
  obtain ⟨hu1, hu2⟩ := rows_basic.2 u hu
  obtain ⟨hv1, hv2⟩ := rows_basic.2 v hv
  rw [fileVec, fileVec, angle_smul_left_of_pos _ _ (scale_pos u),
    angle_smul_right_of_pos _ _ (scale_pos v)]
  exact angle_ge _ _ (realize_ne_zero u hu1 hu2) (realize_ne_zero v hv1 hv2)
    (two_inner_le u v hu1 hv1 h)

/-- The 841 vectors of the file. -/
noncomputable def C841 : Finset (EuclideanSpace ℝ (Fin 12)) := (rows.map fileVec).toFinset

theorem map_pairwise :
    (rows.map fileVec).Pairwise (fun x y => Real.pi / 3 ≤ angle x y) := by
  rw [List.pairwise_map]
  exact rows_pairwise.imp_of_mem fun hu hv h => angle_file _ _ hu hv h

theorem map_nodup : (rows.map fileVec).Nodup := by
  refine map_pairwise.imp_of_mem ?_
  intro x y hx hy h heq
  subst heq
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
  rw [angle_self (fileVec_ne_zero u hu)] at h
  linarith [Real.pi_pos]

/-- The lemma tying the theorem to the file: every vector of `C841` is a row of the file, with
coordinate j equal to (p_j - m_j) / 10^k for its row record. -/
theorem file_vectors (x : EuclideanSpace ℝ (Fin 12)) (hx : x ∈ C841) :
    ∃ u ∈ rows, x = fileVec u ∧ ∀ i : Fin 12, x i = (cz u i : ℝ) / 10 ^ u.k := by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  exact ⟨u, hu, rfl, fileVec_apply u⟩

theorem C841_props :
    C841.card = 841 ∧ (∀ x ∈ C841, x ≠ 0) ∧
      ∀ x ∈ C841, ∀ y ∈ C841, x ≠ y → Real.pi / 3 ≤ angle x y := by
  have : Std.Symm (fun x y : EuclideanSpace ℝ (Fin 12) => Real.pi / 3 ≤ angle x y) :=
    ⟨fun a b hab => by rwa [angle_comm]⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [C841, List.toFinset_card_of_nodup map_nodup, List.length_map, rows_basic.1]
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact fileVec_ne_zero u hu
  · intro x hx y hy hxy
    exact map_pairwise.forall (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) hxy

/-- tau_12 >= 841: there exist 841 non-zero vectors in R^12 whose distinct pairs make an angle of at
least 60 degrees. -/
theorem tau12_ge_841 :
    ∃ C : Finset (EuclideanSpace ℝ (Fin 12)), C.card = 841 ∧ (∀ x ∈ C, x ≠ 0) ∧
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Real.pi / 3 ≤ angle x y :=
  ⟨C841, C841_props⟩

end KN12

#print axioms KN12.tau12_ge_841
#print axioms KN12.file_vectors
