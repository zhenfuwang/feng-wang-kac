import FengWangKac.BoltzmannCoerciveOutgoing

/-! # A large change in the logarithm pays for the incoming contrast -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Q Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}

theorem large_change (hx : 0 < x) (hy : 0 < y)
    (hu : c ≤ u₀) (hu' : c ≤ u₁) (hv : Small B δ ρ v₀ v₁) (hw : Small B δ ρ w₀ w₁)
    (hc : 0 < c) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hr : 0 ≤ ρ) (hB : distance x y ≤ B)
    (he : y*u₁ = v₁*w₁) (hd : δ*distance x y ≤ distance (x*u₀) (v₀*w₀)) :
    c*δ^2*contrast x y ≤ 2*exp 2*contrast (x*u₀) (v₀*w₀) ∨
    c*δ^2*contrast x y ≤ 2*ρ*contrast v₀ v₁ ∨ c*δ^2*contrast x y ≤ 2*ρ*contrast w₀ w₁ := by
  have h := partner_max hu hu' hx hy
  rw [he] at h
  have h₁ := mul_pos hx (hc.trans_le hu)
  have h₂ := mul_pos hv.left hw.left
  have h₃ := mul_pos hv.right hw.right
  by_cases hs : v₁*w₁ ≤ exp 2 * max (x*u₀) (v₀*w₀)
  · refine Or.inl (compare hx hy h₁ h₂ hδ hδ' (exp_pos _).le (h.trans (max_le ?_ hs)) hc.le hd)
    exact (le_max_left _ _).trans (le_mul_of_one_le_left (le_max_of_le_left h₁.le)
      (one_le_exp_iff.mpr (by norm_num)))
  have h₄ : x*u₀ ≤ v₁*w₁ := le_trans ((le_max_left _ _).trans
    (le_mul_of_one_le_left (le_max_of_le_left h₁.le)
      (one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 2)))) (le_of_not_ge hs)
  rw [max_eq_right h₄] at h
  right
  by_cases ha : 1 ≤ distance v₀ v₁
  · exact Or.inl (outgoing_deficit hx hy hv hw hc.le hδ hδ' hr hB h ha)
  refine Or.inr (outgoing_deficit hx hy hw hv hc.le hδ hδ' hr hB
    (h.trans_eq (mul_comm _ _)) ?_)
  by_contra! hb
  apply hs
  have ht := (dist_add hv.left hv.right hw.left hw.right).trans
    (by linarith only [lt_of_not_ge ha,hb] : distance v₀ v₁ + distance w₀ w₁ ≤ 2)
  rw [distance_comm] at ht
  exact (exp_ratio h₃ h₂ ht).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (exp_pos _).le)

end HardRelaxation

end FengWangKac.Boltzmann
