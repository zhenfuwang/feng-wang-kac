import FengWangKac.BoltzmannAppendixExponential

/-! # Choosing the Gaussian exponent after fixing the time horizon and ceiling -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}

def growthRate (b : Angular) (γ B : ℝ) := 2 + 2 * momentCost γ B 1 * b.betaTwo

def ceiling (b : Angular) (γ B T A : ℝ) := 2 * (exp (growthRate b γ B * T) * A)

def Small (b : Angular) (γ K s : ℝ) : Prop :=
  48*s * momentCost γ K K * b.betaTwo ≤ 1 ∧
    massPrice s * momentCost γ K K * b.betaTwo ≤ 1

theorem choose_exponent (b : Angular) (γ K : ℝ) (hd : 0 < d) :
    ∃ s ∈ Ioc (0:ℝ) d, Small b γ K s := by
  have h₁ : Continuous (fun s => 48*s * momentCost γ K K * b.betaTwo) := by fun_prop
  have h₂ : Continuous (fun s => massPrice s * momentCost γ K K * b.betaTwo) := by
    unfold massPrice
    fun_prop
  have he : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioc (0:ℝ) d ∧ Small b γ K s := by
    filter_upwards [Ioc_mem_nhdsGT hd,
      mem_nhdsWithin_of_mem_nhds (h₁.continuousAt.preimage_mem_nhds
        (gt_mem_nhds (by simp : 48*(0:ℝ)*momentCost γ K K*b.betaTwo < 1))),
      mem_nhdsWithin_of_mem_nhds (h₂.continuousAt.preimage_mem_nhds
        (gt_mem_nhds (by simp [massPrice] : massPrice 0*momentCost γ K K*b.betaTwo < 1)))]
      with s hs h₁' h₂'
    exact ⟨hs,le_of_lt h₁',le_of_lt h₂'⟩
  exact he.exists

theorem growthRate_two (b : Angular) (γ : ℝ) (hb : 0 ≤ B) : 2 ≤ growthRate b γ B :=
  le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg zero_le_two (momentCost_nonneg γ hb zero_le_one)) b.second_pos.le)

theorem growthRate_nonneg (b : Angular) (γ : ℝ) (hb : 0 ≤ B) : 0 ≤ growthRate b γ B :=
  zero_le_two.trans (growthRate_two b γ hb)

theorem below_ceiling (hB : 0 ≤ B) (ha : 0 < A) (ht : t ≤ T) (b : Angular) (γ : ℝ) :
    exp (growthRate b γ B*t) * A < ceiling b γ B T A := by
  have he := exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (growthRate_nonneg b γ hB))
  unfold ceiling
  linarith only [mul_le_mul_of_nonneg_right he ha.le,mul_pos (exp_pos (growthRate b γ B*T)) ha]

theorem ceiling_initial (hB : 0 ≤ B) (ha : 0 < A) (ht : 0 ≤ T) (b : Angular) (γ : ℝ) :
    A < ceiling b γ B T A := by simpa using below_ceiling hB ha ht b γ

theorem moment_mono (γ K : ℝ) (hm : M ≤ K) : momentCost γ K M ≤ momentCost γ K K :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left hm zero_le_two)

theorem Small.mass (h : Small b γ K s) (hs : 0 ≤ s) (hb : 0 ≤ B) (hm : M ≤ K) :
    massPrice s * momentCost γ K M * b.betaTwo ≤ growthRate b γ B := by
  refine le_trans ?_ (h.2.trans (one_le_two.trans (growthRate_two _ _ hb)))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (moment_mono γ K hm) (massPrice_nonneg hs)) b.second_pos.le

theorem Small.height (h : Small b γ K s) (hs : 0 ≤ s) (B : ℝ) (hm : M ≤ K) :
    upperPrice γ B s K M * b.betaTwo < growthRate b γ B := by
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (moment_mono γ K hm) (by positivity : 0 ≤ 48*s)) b.second_pos.le
  unfold upperPrice growthRate
  linarith only [he,h.1]

end Regularized
end Appendix

end FengWangKac.Boltzmann
