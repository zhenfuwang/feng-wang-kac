import FengWangKac.BoltzmannHSEzModerate
import FengWangKac.BoltzmannHSUyFisher
import FengWangKac.BoltzmannWFIUniform

/-! # Relative peak growth controlled by the center dissipation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}
namespace Critical

def Controlled (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (T m d : ℝ) : Prop :=
  ∀ ⦃τ c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
    τ ≤ T → u 0 = f → LogSolution b γ u τ c C a A L →
    ∀ t ∈ Icc 0 τ, ∀ v, (∀ w, u t w ≤ u t v) → m ≤ u t v →
      softQ b γ (u t) v < d*(1+Fisher.Center.diss b γ (u t))*u t v

theorem controlled (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) (hc : γ + ν₀ = -2)
    (hl : LocalFisher b γ ν₀) (f : Velocity → ℝ) (T : ℝ) :
    ∃ m d, 0 < d ∧ Controlled b γ f T m d := by
  obtain ⟨K,_,n,hw⟩ := Fisher.Weighted.work_bound hγ hb (by linarith [hγ.1]) hg hd
  obtain ⟨R,m,hR,_,hi⟩ := high_velocity_peaks hb hγ hg hd hc hw f T
  obtain ⟨M,_,d,hp,ha⟩ := moderate_dissipation hl hb hγ hc hR
    (moment 2 f) (Fisher.cubicCap f) (Fisher.information f)
  have he := b.second_pos
  refine ⟨max m M,2*b.betaTwo+d+1,by positivity,?_⟩
  intro τ c C a A L u hT h0 hu t ht v hv hx
  have hf := hu.slice t ht
  have hv' := hf.density.pos v
  have hh := Fisher.Center.diss_nonneg b γ hf.density
  obtain ⟨hm,hM⟩ := max_le_iff.mp hx
  rcases le_total R (bracket v) with ho | ho
  · refine (hi hT h0 hu t ht v hv ho hm).trans_lt (mul_lt_mul_of_pos_right ?_ hv')
    exact lt_of_lt_of_le (by linarith : 2*b.betaTwo < 2*b.betaTwo+d+1)
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hh))
  have hk : Expected volume (Relaxation.weight 2 (u t)) (moment 2 f) := by
    rw [← h0]
    exact ⟨Relaxation.weight_int hf (by decide : 0 < 2),
      (energy_conserved hf hu.initial (LongTime.moments hu hb.folded hγ ht)).le⟩
  have hB := Fisher.regular_cubic hu hb hγ hg hd ht
  have hu' : Fisher.information (u t) ≤ Fisher.information (u 0) :=
    Fisher.regular_antitone hu hb hγ hg hd (left_mem_Icc.mpr hu.time) ht ht.1
  rw [h0] at hB hu'
  exact (ha hf hk hB hu' v ho hM hv).trans_lt (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (by linarith) (by positivity)) hv')

end Critical
end Continuation
end FengWangKac.Boltzmann
