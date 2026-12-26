import FengWangKac.SharpGroupMerge
import FengWangKac.SharpGroupMultiplier

/-!
# Removing a random partition and its inverse eigenvalue multiplier
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {m n r : ℕ} {B C : ℝ}

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {N k : ℕ} {l H a : ℝ} {f : Velocity → ℝ} {R : Configuration N → ℝ}
  {U : Velocity × Velocity → E}

def weightedRows (μ : Measure Velocity) (R : Configuration N → ℝ)
    (a : ℝ) (U : Velocity × Velocity → E) (V : Configuration N) :=
  R V^a * inverseCube V * normalized (centeredRows μ U V)

theorem layout_sizes (hN : 6 ≤ N) :
    let n := N/3
    let k := N-2*n
    0 < n ∧ N ≤ 4*n ∧ n ≤ k ∧ Nonempty (Layout N n k) := by
  dsimp
  refine ⟨by omega, by omega, by omega, ⟨Fintype.equivOfCardEq ?_⟩⟩
  simp only [Fintype.card_sum,Fintype.card_fin]
  omega

theorem remove_partition (hl : 0 < l) (hH : 0 < H) (hf : GaussianProfile l H f)
    (hN : 2 ≤ N) (hn : N ≤ 4*n) (hk : N ≤ 4*k) (hk' : 8*((1:ℝ)+4) ≤ k)
    (e : Layout N n k)
    (hr : Measurable R) (hu : StronglyMeasurable U)
    (hp : 0 ≤ᵐ[law (hf.toPositiveDensity.law : Measure Velocity) N] R)
    (h : ∀ d : Layout N n k,
      let μ := (hf.toPositiveDensity.law : Measure Velocity)
      Integrable (fun V => groupWeight R a multiplier d V * rectangular μ U d V) (law μ N) ∧
      (∫ V, groupWeight R a multiplier d V * rectangular μ U d V ∂law μ N) ≤ (n:ℝ)^2*C) :
    let μ := (hf.toPositiveDensity.law : Measure Velocity)
    Integrable (weightedRows μ R a U) (law μ N) ∧
      (∫ V, weightedRows μ R a U V ∂law μ N) ≤ 16*64*C := by
  intro μ
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (hf.toPositiveDensity.law : Measure Velocity))
  let A (V : Configuration N) := R V ^ a * inverseCube V
  let G (σ : Relabel N) := groupWeight R a multiplier (e.trans σ)
  have hm := ((hr.pow_const a).mul measurable_inverseCube).mul
    (normalized_measurable (μ := μ) hu N)
  have ha : 0 ≤ᵐ[law μ N] A :=
    hp.mono fun _ hv => mul_nonneg (Real.rpow_nonneg hv _) (inverseCube_nonneg _)
  have he (σ : Relabel N) : ∀ᵐ V ∂law μ N, A V ≤ 64 * G σ V := by
    let τ := Layout.reserve (e.trans σ)
    have hs := (ell_subsample hl hH zero_lt_one hk' hf τ).1
    filter_upwards [hp,hs] with V hv hσ
    have h₁ := inverseCube_reserve (by omega : 0 < N) hk τ V hσ
    refine (mul_le_mul_of_nonneg_left h₁ (Real.rpow_nonneg hv a)).trans_eq ?_
    exact mul_left_comm _ _ _
  exact partition_integral hN hn (Layout.disjoint e) (Layout.second_inj e)
    (U := centeredRows μ U) (A := A) (H := G) (by norm_num : (0:ℝ) ≤ 64)
    hm.aemeasurable ha he (fun σ => (h (e.trans σ)).1) (fun σ => (h (e.trans σ)).2)

end FengWangKac.Sharp.Ghost
