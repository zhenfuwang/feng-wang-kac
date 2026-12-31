import FengWangKac.BoltzmannHSUjRecurrence
import FengWangKac.BoltzmannHSLlPeak
import FengWangKac.BoltzmannCriticalTheorem

/-! # Time-uniform boundedness on the critical line via late entropy entry -/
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
namespace Late
open Critical
variable {γ₀ γ₁ γ₂ : ℝ}

def Bounded (q : ℝ → Velocity → ℝ) : Prop :=
  ∃ R > (0:ℝ), ∀ t ≥ 0, ∀ v, q t v ≤ R

theorem bounded (hu : Regular b γ u) (he : Relaxes u (equilibriumDensity (u 0)))
    (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hc : γ+ν₀ = -2) (h : Moderate b γ ν₀)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) : Bounded u := by
  obtain ⟨M,hM,r,hr,hm⟩ := recurrence hb hγ hc h hg hd (u 0)
  obtain ⟨_,_,_,_,_,hf⟩ := hu.slice le_rfl
  obtain ⟨N,hN,η,hη,hn⟩ := Damping.near_peak_data hb hγ (heat_pos hf) (bulk (u 0)) (u 0) M
  obtain ⟨τ,hτ⟩ := eventually_atTop.1 ((eventually_ge_atTop (0:ℝ)).and
    (he.1.eventually (gt_mem_nhds hη)))
  have h₀ := (hτ τ le_rfl).1
  have h₁ : 0 ≤ τ+r := by positivity
  obtain ⟨_,K,_,_,_,hk⟩ := hu (τ+r) h₁
  obtain ⟨s,hs,hs'⟩ := hm hk rfl τ h₀ le_rfl
  have hs₀ := h₀.trans hs.1.le
  have he' : velocityEntropy (u s) (thermal (heat (u 0)) (bulk (u 0))) ≤ η :=
    ((hτ s hs.1.le).2).le
  refine ⟨max K N,lt_max_of_lt_right hN,fun t ht v => ?_⟩
  rcases le_total t s with hl|hl
  · exact ((hk.slice t ⟨ht,hl.trans hs.2⟩).bounds.upper_const v).trans (le_max_left _ _)
  obtain ⟨_,_,_,_,_,ht'⟩ := hu t ht
  exact (hn ⟨le_rfl,hγ.2⟩ hg hd ht' rfl ⟨hs₀,hl⟩ hs' he' t
    (right_mem_Icc.mpr hl) v).le.trans (le_max_right _ _)

end Late
end Continuation
end FengWangKac.Boltzmann
