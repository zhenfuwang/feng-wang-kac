import FengWangKac.BoltzmannHSUjNearby
import FengWangKac.BoltzmannHSLlGlobal

/-! # Testing late entropy entry using only an L¹ perturbation of the reference path -/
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

theorem entropy_threshold (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hη : 0 < η) :
    ∃ δ > (0:ℝ), ∀ ⦃γ Λ c' C' a' A' K T⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      VerySoft γ → Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      LogSolution b γ u T c' C' a' A' K → u 0 = f →
      velocityL1 (u T) (equilibriumDensity f) ≤ δ →
      velocityEntropy (u T) (equilibriumDensity f) ≤ η := by
  let G := entropyCost (equilibriumDensity f) (Fisher.cubicCap f)
  have hG : 0 < G := entropyCost_pos _ _
  refine ⟨η^2/G,by positivity,?_⟩
  intro γ Λ c' C' a' A' K T u hγ hg hd hu h₀ hh
  have ht := right_mem_Icc.mpr hu.time
  have hi := hu.slice T ht
  have hm := LongTime.moments hu hb.folded hγ ht
  rw [h₀] at hm
  have hm' := matching_totals hf.slice
  have he : SameMoments (u T) (equilibriumDensity f) :=
    ⟨hm.mass.trans hm'.mass,fun v => (hm.momentum v).trans (hm'.momentum v),
      hm.energy.trans hm'.energy⟩
  have hB := Fisher.regular_cubic hu hb hγ hg hd ht
  rw [h₀] at hB
  obtain ⟨_,_,_,_,hg'⟩ := thermal_stationary (heat_pos hf.slice) (bulk f)
  refine (entropy_by_distance hi.density hg'.density hi.bounds hg'.bounds
    (log_balance (heat_pos hf.slice) hi.density hi.bounds he) hB).trans ?_
  exact (Real.sqrt_le_iff).mpr ⟨hη.le,(le_div_iff₀' hG).mp hh⟩

theorem distance_add (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) :
    velocityL1 f g ≤ velocityL1 f h + velocityL1 h g := by
  rw [velocityL1_comm h]
  exact l1_triangle hf hg hh

theorem tail_distance (hu : Regular b γ u) (hb : b.Folded) (hγ : VerySoft γ)
    (hη : 0 < η) (hT : 0 ≤ T) (he : velocityEntropy (u T) (equilibriumDensity (u 0)) ≤ η^2/2)
    (ht : T ≤ t) :
    velocityL1 (u t) (equilibriumDensity (u 0)) ≤ η := by
  obtain ⟨_,_,_,_,_,hs⟩ := hu t (hT.trans ht)
  exact Damping.remain_near hs hb hγ (heat_pos hs.initial) hη ⟨hT,ht⟩ he
    (right_mem_Icc.mpr ht)

end Late
end Continuation
end FengWangKac.Boltzmann
