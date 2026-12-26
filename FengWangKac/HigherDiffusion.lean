import FengWangKac.HigherDiffusionNear

/-!
# Lemma 2.7 for every coordinate and every derivative order

Polarization transports the quadratic-form estimates to the diffusion
matrix. One constant suffices for all orders from one through m,
including all ordered coordinate tuples. The choice of diffusion frame
requires no regularity as a function of the base velocity.
-/

noncomputable section
open Real
open scoped ContDiff

namespace FengWangKac
open Higher Bernstein

variable {m k : ℕ} {A α : ℝ} {f : Velocity → ℝ} {σ : Velocity → DiffusionFrame}

namespace HigherDiffusion

private theorem D_polarization {g h : Velocity → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (hh : Differentiable ℝ h)
    (q : Velocity) :
    D q (fun x => (f x - g x - h x) / 2) = fun x => (D q f x - D q g x - D q h x) / 2 := by
  funext x
  have he := (((hf x).hasFDerivAt.sub (hg x).hasFDerivAt).sub
    (hh x).hasFDerivAt).const_mul ((2 : ℝ)⁻¹)
  simp only [Pi.sub_apply] at he
  simp only [D, div_eq_inv_mul, he.fderiv, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, smul_eq_mul]

theorem Data.entry_formula (h : Data m A α f)
    (hσ : ∀ x p, frameQuadratic (σ x) p = landauQuadratic f x p)
    (hk : k ≤ m) (J : Fin k → Fin 3) (i j : Fin 3) :
    orderedD J (entries σ i j) = fun v =>
      (orderedD J (fun x => landauQuadratic f x (basis i + basis j)) v -
       orderedD J (fun x => landauQuadratic f x (basis i)) v -
       orderedD J (fun x => landauQuadratic f x (basis j)) v) / 2 := by
  induction k with
  | zero =>
    funext x
    simp only [orderedD_zero, entries, frame_polarize, hσ]
  | succ k ih =>
    have hk' : k < m := by omega
    rw [← Fin.cons_self_tail J]
    simp only [orderedD_cons, ih hk'.le]
    exact D_polarization (h.regular hk' _ _) (h.regular hk' _ _) (h.regular hk' _ _) _

theorem Data.entry_regular (h : Data m A α f)
    (hσ : ∀ x p, frameQuadratic (σ x) p = landauQuadratic f x p)
    (hk : k < m) (J : Fin k → Fin 3) (i j : Fin 3) :
    Differentiable ℝ (orderedD J (entries σ i j)) := by
  rw [h.entry_formula hσ hk.le]
  simp_rw [div_eq_mul_inv]
  exact (((h.regular hk J (basis i + basis j)).sub (h.regular hk J (basis i))).sub
    (h.regular hk J (basis j))).mul_const ((2 : ℝ)⁻¹)

private theorem entry_bound (hA : 0 < A) (hα : 0 < α)
    (J : Fin k → Fin 3) (i j : Fin 3) :
    ∃ C > (0 : ℝ), 0 < k → ∀ {m : ℕ} {f : Velocity → ℝ} {σ : Velocity → DiffusionFrame},
      Data m A α f → (∀ x p, frameQuadratic (σ x) p = landauQuadratic f x p) →
      k ≤ m → ∀ v, |orderedD J (entries σ i j) v| ≤ C / bracket v ^ (k+1) := by
  by_cases hk : 0 < k
  · obtain ⟨C,hC,hc⟩ := quadratic hA hα J hk (basis i + basis j)
    obtain ⟨E,hE,he⟩ := quadratic hA hα J hk (basis i)
    obtain ⟨B,hB,hb⟩ := quadratic hA hα J hk (basis j)
    refine ⟨(C+E+B)/2, by positivity, ?_⟩
    intro _ m f σ h hσ hm v
    rw [h.entry_formula hσ hm, abs_div, abs_of_pos (zero_lt_two : (0:ℝ) < 2),
      div_right_comm (C+E+B), add_div (C+E) B, add_div C E]
    have h₁ := (abs_sub _ _).trans (add_le_add (hc h hm v) (he h hm v))
    exact div_le_div_of_nonneg_right
      ((abs_sub _ _).trans (add_le_add h₁ (hb h hm v))) zero_le_two
  · exact ⟨1, one_pos, fun h => (hk h).elim⟩

/-- Relative derivative bounds and a Gaussian upper envelope suffice. -/
theorem Data.of_relative {P : ℝ} (hA : 0 < A) (hα : 0 < α) (hP : 0 < P)
    (hs : ContDiff ℝ ∞ f) (hu : ∀ v, f v ≤ A * exp (-α * ‖v‖ ^ 2))
    (hb : ∀ j, j < m → ∀ (J : Fin j → Fin 3) v,
      |orderedD J f v| ≤ P * bracket v ^ j * f v) :
    Data m (P * A) α f := by
  refine ⟨fun _ _ J => (orderedD_smooth hs J).differentiable (by simp),
    mul_pos hP hA, hα, fun j hj J v => ?_⟩
  have hp := bracket_pos v
  refine (hb j hj J v).trans ((mul_le_mul_of_nonneg_left (hu v) (by positivity)).trans_eq ?_)
  ring

end HigherDiffusion

open HigherDiffusion

/-- Lemma 2.7, with a single constant chosen before the density and the
diffusion frame. Each order below m is differentiable and every positive
order k through m has decay of order k+1. -/
theorem landau_higher_entries (m : ℕ) (hA : 0 < A) (hα : 0 < α) :
    ∃ C > (0 : ℝ), ∀ {f : Velocity → ℝ} {σ : Velocity → DiffusionFrame},
      Data m A α f → (∀ x p, frameQuadratic (σ x) p = landauQuadratic f x p) →
      (∀ k, k < m → ∀ (J : Fin k → Fin 3) (i j : Fin 3),
        Differentiable ℝ (orderedD J (entries σ i j))) ∧
      (∀ k, 0 < k → k ≤ m → ∀ (J : Fin k → Fin 3) (i j : Fin 3) v,
        |orderedD J (entries σ i j) v| ≤ C / bracket v ^ (k+1)) := by
  let ι := Σ k : Fin (m+1), (Fin k.val → Fin 3) × Fin 3 × Fin 3
  have hex (x : ι) := entry_bound hA hα x.2.1 x.2.2.1 x.2.2.2
  choose D hD hd using hex
  have hsum : 0 ≤ ∑ x, D x := Finset.sum_nonneg fun x _ => (hD x).le
  refine ⟨(∑ x, D x) + 1, by positivity, ?_⟩
  intro f σ h hσ
  refine ⟨fun k hk => h.entry_regular hσ hk, ?_⟩
  intro k hk hm J i j v
  let x : ι := ⟨⟨k, by omega⟩, J, i, j⟩
  have hx : D x ≤ ∑ y, D y :=
    Finset.single_le_sum (fun y _ => (hD y).le) (Finset.mem_univ x)
  exact (hd x hk h hσ hm v).trans (div_le_div_of_nonneg_right
    (hx.trans (le_add_of_nonneg_right zero_le_one)) (pow_nonneg (bracket_pos v).le _))

end FengWangKac
