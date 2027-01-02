import FengWangKac.BoltzmannTransverseMassCharge
import FengWangKac.BoltzmannSharpCoolingRate

/-! # A separated family of angular intervals in a grazing band -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Transverse
open Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
variable {Ω Ω' : Set Velocity} {u₁ u₂ e₁' e₂' : Velocity} {a₂ b₂ c₂ h₃ : ℝ}
variable {G₁ G₂ G₃ : ℝ} {μ : Measure Velocity}
namespace Peak
open Morrey
variable {j₀ : ℕ} {i₁ i₂ i₃ i₄ : Fin n} {θ : Fin n → ℝ}
variable {ξ₀' : Spin} {w₀ : Frame} {u₃ : ℝ → ℝ} {X₁ V₀ W₀ U₁ Y₁ c₁ a₁ : ℝ}

def slot (r : ℝ) (i : Fin n) :=
  Ioc (r+i.val*(r/n)) (r+i.val*(r/n)+r/n/2)

theorem count (i : Fin n) : (0:ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt i.isLt

theorem inside (hr : 0 < r) (hs : s ∈ slot r i₁) : s ∈ band r := by
  have hn := count i₁
  have h₁ : (i₁.val:ℝ)+1 ≤ n := by exact_mod_cast i₁.isLt
  have ht := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ r/n)
  rw [mul_div_cancel₀ _ hn.ne'] at ht
  exact ⟨lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hs.1,
    by linarith only [hs.2,ht,show 0 < r/n by positivity]⟩

theorem separated (hr : 0 < r) (hi : i₁ < i₂) (hs : s ∈ slot r i₁) (ht : t ∈ slot r i₂) :
    r/n/2 < t-s := by
  have hn := count i₁
  have h₁ : (i₁.val:ℝ)+1 ≤ i₂.val := by exact_mod_cast (show i₁.val + 1 ≤ i₂.val from hi)
  linarith only [hs.2,ht.1,mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ r/n)]

theorem folded (hr : 0 < r) (he : 2*r ≤ π/2) (hs : s ∈ slot r i₁) : FoldAngle s :=
  ⟨hr.trans (inside hr hs).1,(inside hr hs).2.trans he⟩

theorem tan_step (hs : FoldAngle s) (ht : FoldAngle t) (h : s ≤ t) :
    (t-s)/2 ≤ tan (t/2) - tan (s/2) := by
  have hc : ∀ y ∈ Icc (s/2) (t/2), 0 < cos y := fun y hy =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1,hy.1,Real.pi_pos],
      by linarith [ht.2,hy.2,Real.pi_pos]⟩
  have h₁ : ContinuousOn tan (Icc (s/2) (t/2)) :=
    Real.continuousOn_tan.mono fun y hy => (hc y hy).ne'
  have h₂ : MonotoneOn (fun y => tan y - y) (Icc (s/2) (t/2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (h₁.sub continuousOn_id)
    · exact fun y hy => ((Real.hasDerivAt_tan (hc y (interior_subset hy)).ne').sub
        (hasDerivAt_id y)).differentiableAt.differentiableWithinAt
    intro y hy
    have hp := hc y (interior_subset hy)
    simp only [id_eq]
    rw [Real.deriv_tan_sub_id _ hp.ne',sub_nonneg,le_div_iff₀ (by positivity),one_mul]
    exact pow_le_one₀ hp.le (cos_le_one _)
  have h' : s/2 ≤ t/2 := by linarith
  linarith only [h₂ (left_mem_Icc.mpr h') (right_mem_Icc.mpr h') h']

end Peak
end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity
