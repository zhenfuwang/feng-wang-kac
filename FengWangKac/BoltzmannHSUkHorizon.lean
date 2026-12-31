import FengWangKac.BoltzmannHSUkControl

/-! # A finite observation horizon for time-uniform tracking -/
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

variable {I N : ℝ}
theorem finite_tracking (hq : Regular b γ₁ q)
    (he : Tendsto (fun t => velocityL1 (q t) (equilibriumDensity (q 0))) atTop (𝓝 0))
    (hb : PowerAngles b β ν₀ (π/2) l D) (h₀ : VerySoft γ₀) (n : ℕ) (I N : ℝ)
    (hε : 0 < ε) :
    ∃ T > (0:ℝ), ∃ δ > (0:ℝ), ∀ ⦃γ τ : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      Control b γ₀ γ τ I N n u →
      (∀ t ∈ Icc 0 (min τ T), velocityL1 (u t) (q t) ≤ δ) →
      ∀ t ∈ Icc 0 τ, velocityL1 (u t) (q t) ≤ ε := by
  obtain ⟨_,_,_,_,_,hf⟩ := hq.slice le_rfl
  have hH := heat_pos hf
  have hg := thermal_density hH (bulk (q 0))
  obtain ⟨η,hη,hs⟩ := stay hb h₀ hH (bulk (q 0)) n I N (half_pos hε)
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((eventually_gt_atTop (0:ℝ)).and
    (he.eventually (gt_mem_nhds (lt_min (half_pos hε) (half_pos hη)))))
  have ht := (hT T le_rfl).1
  refine ⟨T,ht,min ε (η/2),lt_min hε (half_pos hη),?_⟩
  intro γ τ u hi hl t ht'
  rcases le_total t T with h|h
  · exact (hl t ⟨ht'.1,le_min ht'.2 h⟩).trans (min_le_left _ _)
  obtain ⟨_,_,_,_,_,hu⟩ := hi.stopped
  have hτ : T ∈ Icc 0 τ := ⟨ht.le,h.trans ht'.2⟩
  have hδ : velocityL1 (u T) (equilibriumDensity (q 0)) ≤ η := by
    refine (distance_add (hu.slice T hτ).density.integrable hg.integrable
      (hq.density ht.le).integrable).trans ?_
    have hj := (hl T ⟨ht.le,le_min hτ.2 le_rfl⟩).trans (min_le_right _ _)
    exact (add_le_add hj (lt_min_iff.mp (hT T le_rfl).2).2.le).trans_eq (add_halves η)
  exact (l1_triangle (hu.slice t ht').density.integrable (hq.density ht'.1).integrable
    hg.integrable).trans ((add_le_add (hs hi hτ hδ t ⟨h,ht'.2⟩)
      (lt_min_iff.mp (hT t h).2).1.le).trans_eq (add_halves ε))

theorem compare_stopped (hb : b.Folded) (hγ : VerySoft γ)
    (hu : LogSolution b γ u τ c C a A L)
    (hg : LogSolution b γ q T c' C' a' A' L') (hi : u 0 = q 0) :
    EqOn u q (Icc 0 (min τ T)) := by
  have hm := le_min hu.time hg.time
  exact fun _ ht =>
    regular_unique (restrict_solution hu ⟨hm,min_le_left _ _⟩)
      (restrict_solution hg ⟨hm,min_le_right _ _⟩) hb hγ hi ht

end Late
end Continuation
end FengWangKac.Boltzmann
