import FengWangKac.BoltzmannHSUkDistance

/-! # Bounds uniform over all initial laws of controlled moment and information -/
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
/-- The controlled quantities of a stopped comparison path. -/
structure Control (b : Angular) (γ₀ γ τ I N : ℝ) (n : ℕ)
    (u : ℝ → Velocity → ℝ) : Prop where
  range : γ ∈ Icc γ₀ (-2)
  coercive : ∃ Λ, Fisher.SphereGap (unfolded b) Λ ∧ γ^2 ≤ 4*Λ
  stopped : ∃ c C a A L, LogSolution b γ u τ c C a A L
  info : Fisher.information (u 0) ≤ I
  moment_bound : moment (2*(n+6)) (u 0) ≤ N

theorem Control.exponent (hu : Control b γ₀ γ τ I N n u) (h₀ : VerySoft γ₀) :
    VerySoft γ := ⟨h₀.1.trans_le hu.range.1,hu.range.2⟩

theorem comparison_height (hq : Regular b γ₁ q) (hr : Bounded q)
    (hb : PowerAngles b β ν₀ (π/2) l D) (h₀ : VerySoft γ₀) (U I : ℝ) :
    ∃ n : ℕ, ∀ N : ℝ, ∃ M > (0:ℝ), ∃ δ > (0:ℝ),
      ∀ ⦃γ τ : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      Control b γ₀ γ τ I N n u → (∀ y, u 0 y ≤ U) →
      (∀ t ∈ Icc 0 τ, velocityL1 (u t) (q t) ≤ δ) →
      ∀ t ∈ Icc 0 τ, ∀ y, u t y < M := by
  obtain ⟨R,_,hR⟩ := hr
  obtain ⟨γ₂,n,α,h⟩ := Damping.split_exists h₀
  refine ⟨n,fun N => ?_⟩
  obtain ⟨K,_,hk⟩ := Uniform.moments hb h₀ n I N
  obtain ⟨M,hM,hU,δ,hδ,hm⟩ := h.height hb K (sobolevFactor ^ 6 * (I / 4) ^ 3) K U R
  refine ⟨M,hM,δ,hδ,?_⟩
  intro γ τ u hi hcap hs
  obtain ⟨Λ,hg,hd⟩ := hi.coercive
  obtain ⟨_,_,_,_,_,hu⟩ := hi.stopped
  have hγ' := hi.exponent h₀
  refine Damping.below hu hb.folded hγ' (left_mem_Icc.mpr hu.time) hM
    (fun v => (hcap v).trans_lt hU) ?_
  intro r hr v hv hh
  have hr' := Ioc_subset_Icc_self hr
  have hf := hu.slice r hr'
  have hK := hk hi.range hg hd hu hi.info hi.moment_bound r hr'
  have hn := h.degree
  have h₂ := (Uniform.moment_le hf (by omega : 0 < n) (by omega : 2 ≤ n)).trans hK
  have ht := hq.density hr.1.le
  exact hm hγ' hi.range.1 hf ⟨weight_int hf (by omega),hK⟩ ⟨weight_int hf (by decide),h₂⟩
    ((Fisher.regular_cubic hu hb hγ' hg hd hr').trans (Uniform.cubic_cap hi.info)) ht.integrable
    (fun y => (ht.pos y).le) (hR r hr.1.le) (hs r hr') hv hh

/-- Once a stopped path enters a sufficiently small L¹ ball around a fixed
Maxwellian it stays in a prescribed larger ball up to its stopping time. -/
theorem stay (hb : PowerAngles b β ν₀ (π/2) l D)
    (h₀ : VerySoft γ₀) (hT : 0 < T) (w : Velocity) (n : ℕ) (I N : ℝ) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ ⦃γ τ s : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      Control b γ₀ γ τ I N n u → s ∈ Icc 0 τ →
      velocityL1 (u s) (thermal T w) ≤ δ →
      ∀ t ∈ Icc s τ, velocityL1 (u t) (thermal T w) ≤ ε := by
  obtain ⟨K,_,hk⟩ := Uniform.moments_even hb h₀ n I N
  obtain ⟨_,_,_,_,hg⟩ := thermal_stationary hT w
  obtain ⟨δ,hδ,ht⟩ := entropy_window hg.density hg.bounds
    (sobolevFactor ^ 6 * (I / 4) ^ 3) K (by positivity : 0 < ε^2/2)
  refine ⟨δ,hδ,?_⟩
  intro γ τ s u hi hs he t hts
  obtain ⟨Λ,hg,hd⟩ := hi.coercive
  obtain ⟨_,_,_,_,_,hu⟩ := hi.stopped
  have hγ' := hi.exponent h₀
  have hf := hu.slice s hs
  have hK := hk hi.range hg hd hu hi.info hi.moment_bound s hs
  have h₄ := (Uniform.moment_le hf (by omega : 0 < 2*(n+6)) (by omega : 4 ≤ 2*(n+6))).trans hK
  have hc := (Fisher.regular_cubic hu hb hγ' hg hd hs).trans (Uniform.cubic_cap hi.info)
  exact Damping.remain_near hu hb.folded hγ' hT hε hs
    (ht hf.density hf.bounds hc ⟨weight_int hf (by decide),h₄⟩ he) hts

end Late
end Continuation
end FengWangKac.Boltzmann
