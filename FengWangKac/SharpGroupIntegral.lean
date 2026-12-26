import FengWangKac.SharpGroupNormalized

/-!
# Integrating the partition estimate with a separate weight on each group
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {m n r : ℕ} {B C : ℝ}

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N : ℕ} {I J : Fin n → Fin N}

theorem partition_integral (hN : 2 ≤ N) (hn : N ≤ 4*n)
    (hd : ∀ a b, I a ≠ J b) (hj : Function.Injective J)
    {U : α → Fin N → Fin N → E} {A : α → ℝ} {H : Relabel N → α → ℝ}
    {c : ℝ} (hc : 0 ≤ c)
    (hm : AEMeasurable (fun x => A x * normalized (U x)) μ)
    (hp : 0 ≤ᵐ[μ] A) (he : ∀ σ, ∀ᵐ x ∂μ, A x ≤ c * H σ x)
    (hi : ∀ σ, Integrable (fun x => H σ x * groupRows I J (U x) σ) μ)
    (hb : ∀ σ, (∫ x, H σ x * groupRows I J (U x) σ ∂μ) ≤ (n:ℝ)^2 * C) :
    Integrable (fun x => A x * normalized (U x)) μ ∧
      (∫ x, A x * normalized (U x) ∂μ) ≤ 16 * c * C := by
  have hn' : 0 < n := by omega
  let K := (n:ℝ)^2 * permCount N
  have hk : 0 < K := mul_pos (by positivity) (permCount_pos _)
  let g (σ : Relabel N) (x : α) := H σ x * groupRows I J (U x) σ
  have hle : ∀ᵐ x ∂μ, ‖A x * normalized (U x)‖ ≤ (16*c/K) * ∑ σ, g σ x := by
    filter_upwards [hp,ae_all_iff.mpr he] with x hx hy
    rw [Real.norm_of_nonneg (mul_nonneg hx (normalized_nonneg _)),div_mul_eq_mul_div,
      le_div_iff₀ hk]
    calc
      _ = A x * (K * normalized (U x)) := by ring
      _ ≤ A x * (16 * ∑ σ, groupRows I J (U x) σ) :=
        mul_le_mul_of_nonneg_left (normalized_bound hN hn hd hj _) hx
      _ ≤ _ := by
        rw [← mul_assoc,mul_sum,mul_sum]
        refine sum_le_sum fun σ _ => ?_
        have hn₀ : 0 ≤ groupRows I J (U x) σ := sum_nonneg fun _ _ => sq_nonneg _
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (hy σ) (by norm_num : (0:ℝ) ≤ 16)) hn₀).trans_eq (by unfold g; ring)
  have hg := (integrable_finset_sum (f := g) univ fun σ _ => hi σ).const_mul (16*c/K)
  have hf := hg.mono' hm.aestronglyMeasurable hle
  refine ⟨hf,(integral_mono_ae hf hg
    (hle.mono fun _ h => (le_abs_self _).trans h)).trans ?_⟩
  rw [integral_const_mul,integral_finset_sum univ fun σ _ => hi σ]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ => hb σ)
    (by positivity : 0 ≤ 16*c/K)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,div_mul_eq_mul_div,div_eq_iff hk.ne']
  unfold K permCount
  ring

end FengWangKac.Sharp.Ghost
