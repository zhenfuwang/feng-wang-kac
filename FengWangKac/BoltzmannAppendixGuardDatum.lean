import FengWangKac.BoltzmannAppendixGuardTail

/-! # Changing between normalized and unnormalized Gaussian quotients of the prescribed mixture -/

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

def width (s : ℝ) := 1/(2*s)

def unitScale (s : ℝ) := thermalScale (width s)

def quotient (s : ℝ) (f : Velocity → ℝ) (v : Velocity) :=
  (unitScale s)⁻¹ * profile s f v

theorem width_pos (hs : 0 < s) : 0 < width s := by unfold width; positivity

theorem unitScale_pos (hs : 0 < s) : 0 < unitScale s := thermalScale_pos (width_pos hs)

theorem thermal_width (hs : 0 < s) (v : Velocity) :
    thermal (width s) 0 v = unitScale s * exp (-s*‖v‖^2) := by
  rw [thermal,sub_zero,bell,show 1/(2*width s) = s by unfold width; field_simp]
  rfl

theorem dressed_quotient (hs : 0 < s) (f : Velocity → ℝ) :
    dressed (width s) (quotient s f) = f := by
  funext v
  rw [dressed,thermal_width hs,quotient,mul_mul_mul_comm,mul_inv_cancel₀
    (unitScale_pos hs).ne',one_mul,profile_equation]

theorem profile_dressed (hs : 0 < s) (h : Velocity → ℝ) :
    profile s (dressed (width s) h) = fun v => unitScale s * h v := by
  funext v
  rw [profile,dressed,thermal_width hs,← mul_assoc,mul_left_comm,← exp_add,
    neg_mul,add_neg_cancel,exp_zero,mul_one]

theorem guard_mixture (hf : Datum f C a L) (hs : 0 ≤ s) (ha : s < a) (δ : ℝ) :
    ∃ K, Guard 2 (profile s (approximation f s δ)) K 1 1 := by
  obtain ⟨K,hk⟩ := guard_profile hf hs ha
  obtain ⟨M,hm⟩ := guard_tail s
  rw [approximation,profile_mix]
  exact ⟨_,(hk.scale (1-δ)).add (hm.scale δ)⟩

theorem quotient_datum (hf : Datum f C a L) (hs : s ∈ Ioc (0:ℝ) 1)
    (hd : 0 < d) (ha : s ≤ a-d) (he : δ ∈ Ioc (0:ℝ) 1) (hk : startPrice C d ≤ K) :
    let h := quotient s (approximation f s δ)
    (∃ L' R, 1 ≤ L' ∧ Guard 2 h ((unitScale s)⁻¹ * K) L' R) ∧
    (∃ c > 0, ∀ v, c*tail 8 v ≤ h v) := by
  have hp := unitScale_pos hs.1
  have hδ := Ioc_subset_Icc_self he
  have h₁ := inv_pos.mpr hp
  have h₂ := mul_pos he.1 (tailScale_pos hs.1.le)
  have h₃ := (startPrice_pos _ _).trans_le hk
  have hs' (v) := initial_profile hf hs hd ha hδ v
  constructor
  · obtain ⟨M,hm⟩ := guard_mixture hf hs.1.le (by linarith) δ
    have hb (v) : |quotient s (approximation f s δ) v| ≤ (unitScale s)⁻¹ * K := by
      have hu := (mul_pos h₂ (tail_pos _ _)).trans_le (hs' v).1
      rw [quotient,abs_of_pos (mul_pos h₁ hu)]
      exact mul_le_mul_of_nonneg_left ((initial_cap hf hs hd ha hδ v).trans hk) h₁.le
    obtain ⟨L',R,hL,_,hg⟩ := (hm.scale (unitScale s)⁻¹).restart le_rfl (mul_pos h₁ h₃) hb
    exact ⟨_,_,hL,hg⟩
  refine ⟨_,mul_pos h₁ h₂,fun v => ?_⟩
  rw [quotient,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hs' v).1 h₁.le

end Regularized
end Appendix

end FengWangKac.Boltzmann
