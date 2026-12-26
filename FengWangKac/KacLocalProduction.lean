import FengWangKac.KacPairLimit
import FengWangKac.KacLocalLimit
import FengWangKac.KacMollifiedFlux

/-!
# From the spatial pair limits to the local entropy balance

Summing over the finitely many pairs keeps a bound independent of time.
The mollifier scale is selected using the support of the local test
before the time-dependent densities and scores are used.
-/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff InnerProductSpace Topology

namespace FengWangKac
namespace KacBump

variable {N : ℕ} {K L : Set (Configuration N)} {χ : Configuration N → ℝ}
  {C c D d B : ℝ}

def costRate (χ : Configuration N → ℝ) (n : ℕ) (F : Configuration N → ℝ) :=
  -(∫ V, localEntropyTest χ n F V * particleMollifiedRate n F V)

theorem cost_limit (hC : 0 < C) (hc : 0 < c) (hD : 0 < D) (hd : 0 < d)
    (hB : 0 < B) (hχ : ContDiff ℝ ∞ χ) (hK : IsCompact K) (hk : tsupport χ ⊆ K)
    (hL : IsCompact L) (hkl : K ⊆ L) (hs : ∀ W ∈ L, Function.Injective W)
    (hu : ∀ᶠ n : ℕ in atTop, ∀ V ∈ K, ∀ W, ‖V - W‖ ≤ 1 / ((n : ℝ) + 1) → W ∈ L) :
    ∃ M : ℝ, ∀ (F : Configuration N → ℝ) (A : Configuration N → Configuration N),
      Integrable F → HasWeakScore F A →
      (∀ᵐ W ∂volume, d * exp (-D * energy W) ≤ F W ∧ F W ≤ C * exp (-c * energy W)) →
      (∀ k, Integrable (fun V => ‖A V k‖ ^ 2 * F V) ∧ (∫ V, ‖A V k‖ ^ 2 * F V) ≤ B) →
      Integrable (localEntropyCost χ F A) ∧
      Tendsto (fun n => costRate χ n F) atTop (𝓝 (∫ V, localEntropyCost χ F A V)) ∧
      ∀ n : ℕ, (∀ V ∈ K, ∀ W, ‖V - W‖ ≤ 1 / ((n : ℝ) + 1) → W ∈ L) →
        |costRate χ n F| ≤ M := by
  choose! H _ hH using fun i j (hij : i ≠ j) =>
    localEntropyPair_limit hC hc hD hd hB hχ hK hk hL hkl hs hij
  refine ⟨(∑ i, ∑ j ∈ Finset.Ioi i, H i j) / N,?_⟩
  intro F A hi ha hf hw
  let Z := fun (i j : Fin N) (n : ℕ) (V : Configuration N) =>
    ⟪particleGradient (localEntropyTest χ n F) i V - particleGradient (localEntropyTest χ n F) j V,
      particleMollify n (localPairFlux L F A i j) V⟫_ℝ
  have hp (i j : Fin N) (hij : i ≠ j) :
      ParticleIntegralLimit (Z i j) (localEntropyPair χ F A i j) (H i j) :=
    hH i j hij F A hi ha hf hw
  have hpos (n : ℕ) (V : Configuration N) : 0 < particleMollify n F V :=
    (mul_pos hd (exp_pos _)).trans_le (particleMollify_gaussian hC hc hD hd hi hf n V).1
  have hform (n : ℕ) (hn : ∀ V ∈ K, ∀ W, ‖V - W‖ ≤ 1 / ((n : ℝ) + 1) → W ∈ L) :
      costRate χ n F = (∑ i, ∑ j ∈ Finset.Ioi i, ∫ V, Z i j n V) / N := by
    rw [costRate,ha.integral_particleMollifiedRate hi hK hL hs hn
      (localEntropyTest_smooth hχ hi (hpos n))
      (localEntropyTest_support ((subset_tsupport _).trans hk)),neg_div,neg_neg]
  have hj (i : Fin N) : Integrable (fun V => ∑ j ∈ Finset.Ioi i, localEntropyPair χ F A i j V) :=
    integrable_finset_sum _ fun j h => (hp i j (Finset.mem_Ioi.mp h).ne).integrable_limit
  rw [funext (localEntropyCost_eq_sum χ F A)]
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

end KacBump
end FengWangKac
