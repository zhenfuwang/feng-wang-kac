import FengWangKac.SharpPowerPairLimit
import FengWangKac.KacLocalProduction

/-!
# Local limit in the power balance

A finite sum of pairwise limits gives a bound uniform in the scale of
the regularization, the power, and the choice of test with given bounds.
-/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff InnerProductSpace Topology

namespace FengWangKac.Sharp.PowerLocal

open KacPairLimit

variable {N : ℕ} {K L : Set (Configuration N)} {χ F : Configuration N → ℝ}
  {C c D d B R S q : ℝ}

def cost (χ : Configuration N → ℝ) (q : ℝ) (F : Configuration N → ℝ)
    (A : Configuration N → Configuration N) (V : Configuration N) :=
  (∑ i, ∑ j ∈ Finset.Ioi i, pair χ q F A i j V) / N

theorem test_smooth {n : ℕ} (hχ : ContDiff ℝ ∞ χ)
    (hi : Integrable F) (hp : ∀ V, 0 < particleMollify n F V) :
    ContDiff ℝ ∞ (test χ q n F) :=
  hχ.mul ((particleMollify_smooth hi.locallyIntegrable n).rpow_const_of_ne
    (fun V => (hp V).ne'))

theorem test_support {n : ℕ} (hs : Function.support χ ⊆ K) :
    Function.support (test χ q n F) ⊆ K := by
  intro V hv
  exact hs (left_ne_zero_of_mul hv)

def costRate (χ : Configuration N → ℝ) (q : ℝ) (n : ℕ) (F : Configuration N → ℝ) :=
  -(∫ V, test χ q n F V * particleMollifiedRate n F V)

theorem cost_limit (hC : 0 < C) (hc : 0 < c) (hD : 0 < D) (hd : 0 < d)
    (hB : 0 < B) (hR : 0 ≤ R) (hS : 0 ≤ S) (hK : IsCompact K)
    (hL : IsCompact L) (hkl : K ⊆ L) (hs : ∀ W ∈ L, Function.Injective W)
    (hu : ∀ᶠ n : ℕ in atTop, ∀ V ∈ K, ∀ W, ‖V - W‖ ≤ 1 / ((n : ℝ) + 1) → W ∈ L) :
    ∃ M : ℝ, ∀ (χ : Configuration N → ℝ) (q : ℝ),
      ContDiff ℝ ∞ χ → tsupport χ ⊆ K → (∀ V, ‖χ V‖ ≤ R) →
      (∀ i j, (∫ V, ‖cutoffField χ i j V‖ ^ 2) ≤ S) → q ∈ Icc 0 1 →
      ∀ (F : Configuration N → ℝ) (A : Configuration N → Configuration N),
      Integrable F → HasWeakScore F A →
      (∀ᵐ W ∂volume, d * exp (-D * energy W) ≤ F W ∧ F W ≤ C * exp (-c * energy W)) →
      (∀ k, Integrable (fun V => ‖A V k‖ ^ 2 * F V) ∧ (∫ V, ‖A V k‖ ^ 2 * F V) ≤ B) →
      Integrable (cost χ q F A) ∧
      Tendsto (fun n => costRate χ q n F) atTop (𝓝 (∫ V, cost χ q F A V)) ∧
      ∀ n : ℕ, (∀ V ∈ K, ∀ W, ‖V - W‖ ≤ 1 / ((n : ℝ) + 1) → W ∈ L) →
        |costRate χ q n F| ≤ M := by
  choose! H _ hH using fun i j (hij : i ≠ j) =>
    pair_limit hC hc hD hd hB hR hS hK hL hkl hs hij
  refine ⟨(∑ i, ∑ j ∈ Finset.Ioi i, H i j) / N,?_⟩
  intro χ q hχ hk hχb hχs hq F A hi ha hf hw
  let Z := fun (i j : Fin N) (n : ℕ) (V : Configuration N) =>
    ⟪particleGradient (test χ q n F) i V - particleGradient (test χ q n F) j V,
      particleMollify n (localPairFlux L F A i j) V⟫_ℝ
  have hp (i j : Fin N) (hij : i ≠ j) :
      ParticleIntegralLimit (Z i j) (pair χ q F A i j) (H i j) :=
    hH i j hij χ q hχ hk hχb (hχs i j) hq F A hi ha hf hw
  have hpos (n : ℕ) (V : Configuration N) : 0 < particleMollify n F V :=
    (mul_pos hd (exp_pos _)).trans_le (particleMollify_gaussian hC hc hD hd hi hf n V).1
  have hform (n : ℕ) (hn : ∀ V ∈ K, ∀ W, ‖V - W‖ ≤ 1 / ((n : ℝ) + 1) → W ∈ L) :
      costRate χ q n F = (∑ i, ∑ j ∈ Finset.Ioi i, ∫ V, Z i j n V) / N := by
    rw [costRate,ha.integral_particleMollifiedRate hi hK hL hs hn
      (test_smooth (q := q) hχ hi (hpos n))
      (test_support ((subset_tsupport _).trans hk)),neg_div,neg_neg]
  have hj (i : Fin N) : Integrable (fun V => ∑ j ∈ Finset.Ioi i, pair χ q F A i j V) :=
    integrable_finset_sum _ fun j h => (hp i j (Finset.mem_Ioi.mp h).ne).integrable_limit
  unfold cost
  refine ⟨(integrable_finset_sum _ (fun i _ => hj i)).div_const _,?_,?_⟩
  · rw [integral_div,integral_finset_sum _ (fun i _ => hj i)]
    refine Tendsto.congr' (hu.mono (fun n hn => (hform n hn).symm)) ?_
    apply Tendsto.div_const
    refine tendsto_finset_sum _ (fun i _ => ?_)
    rw [integral_finset_sum _ (fun j hj => (hp i j (Finset.mem_Ioi.mp hj).ne).integrable_limit)]
    exact tendsto_finset_sum _ fun j hj => (hp i j (Finset.mem_Ioi.mp hj).ne).tendsto
  · intro n hn
    rw [hform n hn,abs_div,abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    exact (hp i j (Finset.mem_Ioi.mp hj).ne).bound n

end FengWangKac.Sharp.PowerLocal
