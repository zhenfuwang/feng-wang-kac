import FengWangKac.BoltzmannHSUkHorizon

/-! # Time-uniform stability under simultaneous perturbations of datum and exponent -/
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
/-- The global solution map is open and uniformly continuous at a bounded
relaxing trajectory in the L¹ topology with uniform initial upper, Fisher
and finite moment bounds. The fourth and higher moments are allowed to
vary, as are the mean and temperature. -/
theorem global_perturbation (hq : Regular b γ₁ q) (hr : Bounded q)
    (he : Tendsto (fun t => velocityL1 (q t) (equilibriumDensity (q 0))) atTop (𝓝 0))
    (hb : PowerAngles b β ν₀ (π/2) l D) (h₁ : VerySoft γ₁)
    (hU : 0 < U) (I : ℝ) :
    ∃ n : ℕ, ∀ N : ℝ, ∃ M > (0:ℝ), ∀ ε > (0:ℝ), ∃ δ > (0:ℝ),
      ∀ᶠ γ in 𝓝[Ioc (-3:ℝ) (-2)] γ₁, ∀ ⦃C a L Λ : ℝ⦄ ⦃f : Velocity → ℝ⦄
        (hf : Datum f C a L) (hγ : VerySoft γ),
        Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ → C ≤ U →
        Fisher.information f ≤ I → moment (2*(n+6)) f ≤ N → velocityL1 f (q 0) ≤ δ →
        ∃ u, GlobalClassical b γ u ∧ Conclusions b γ f C a L u (particles hf.slice hb.folded hγ) ∧
          ∀ t ≥ 0, velocityL1 (u t) (q t) ≤ ε ∧ ∀ y, u t y ≤ M := by
  obtain ⟨γ₀,h₀,hγ⟩ := exists_between h₁.1
  have h₀' : VerySoft γ₀ := ⟨h₀,hγ.le.trans h₁.2⟩
  obtain ⟨n,hc⟩ := comparison_height hq hr hb h₀' U I
  refine ⟨n,fun N => ?_⟩
  obtain ⟨M,hM,d,hd,hcap⟩ := hc N
  refine ⟨M,hM,fun ε hε => ?_⟩
  obtain ⟨T,hT,η,hη,ht⟩ := finite_tracking hq he hb h₀' n I N (lt_min hε hd)
  obtain ⟨_,_,_,_,_,hTq⟩ := hq T hT.le
  obtain ⟨δ,hδ,_,_,hN⟩ := Stability.neighborhood hb h₁ hTq hT hU hη
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hN,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hγ)] with γ hn hγ'
  intro C a L Λ f hf hγ hg hd hC hI hN hδ'
  obtain ⟨w,_,_,_,_,hw₀,hw,_,_,hw'⟩ := hn hf hC hδ'
  have hit {τ c K s A R : ℝ} {u : ℝ → Velocity → ℝ}
      (hu : LogSolution b γ u τ c K s A R) (hi : u 0 = f) :
      ∀ t ∈ Icc 0 τ, velocityL1 (u t) (q t) ≤ ε ∧ ∀ y, u t y ≤ M := by
    have hs : Control b γ₀ γ τ I N n u :=
      ⟨⟨le_of_lt hγ',hγ.2⟩,⟨Λ,hg,hd⟩,⟨_,_,_,_,_,hu⟩,by rwa [hi],by rwa [hi]⟩
    have hl := ht hs (by
      intro t ht'
      rw [compare_stopped hb.folded hγ hu hw (hi.trans hw₀.symm) ht']
      exact (hw' t ⟨ht'.1,ht'.2.trans (min_le_right _ _)⟩).1)
    have hh : ∀ y, u 0 y ≤ U := by
      rw [hi]
      exact fun y => (hf.upper y).trans
        ((bell_cap hf.amplitude.le hf.decay.le y).trans hC)
    have hm := hcap hs hh (fun t ht' => (le_min_iff.mp (hl t ht')).2)
    exact fun t ht' => ⟨(le_min_iff.mp (hl t ht')).1,fun y => (hm t ht' y).le⟩
  have hh : Damping.TerminalBound b γ f M := by
    intro τ c K s A R u hu hi
    exact (hit hu hi τ (right_mem_Icc.mpr hu.time)).2
  obtain ⟨u,hu,hc,_⟩ := hh.global hf hb hγ hg hd
  refine ⟨u,hu,hc,fun t ht' => ?_⟩
  obtain ⟨_,_,_,_,_,hs⟩ := hc.solution.regular t ht'
  exact hit hs hc.initial t (right_mem_Icc.mpr ht')

end Late
end Continuation
end FengWangKac.Boltzmann
