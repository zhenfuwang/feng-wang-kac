import FengWangKac.BoltzmannHSUjRobust

/-! # Global stability across the critical line under the moderate-peak estimate -/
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

theorem Robust.interval {hf : Datum f C a L} {hb : b.Folded}
    (h : Robust b γ₁ f C a L q hf hb)
    (h₁ : VerySoft γ₁) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ₁^2 < 4*Λ) :
    ∃ M > (0:ℝ), ∀ ε > (0:ℝ), ∃ d > (0:ℝ), -3 < γ₁-d ∧
      ∀ γ ∈ Icc (γ₁-d) γ₁, ∃ hγ : VerySoft γ, ∃ u,
        GlobalClassical b γ u ∧ Conclusions b γ f C a L u (particles hf.slice hb hγ) ∧
        ∀ t ≥ 0, velocityL1 (u t) (q t) ≤ ε ∧ ∀ v, u t v ≤ M := by
  obtain ⟨M,hM,hm⟩ := h
  refine ⟨M,hM,fun ε hε => ?_⟩
  have hh : ∀ᶠ γ in 𝓝[Ioc (-3:ℝ) (-2)] γ₁, γ^2 < 4*Λ :=
    ((continuousAt_id.pow 2).continuousWithinAt).eventually (gt_mem_nhds hd)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhdsWithin_iff.mp ((hm ε hε).and hh)
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min hr (show 0 < γ₁+3 by linarith [h₁.1]))
  obtain ⟨h₂,h₃⟩ := lt_min_iff.mp hd'
  have hl : -3 < γ₁-d := by linarith
  refine ⟨d,hd,hl,?_⟩
  intro γ hγ
  have hγ' : VerySoft γ := ⟨hl.trans_le hγ.1,hγ.2.trans h₁.2⟩
  have hi : γ ∈ Metric.ball γ₁ r ∩ Ioc (-3:ℝ) (-2) := by
    refine ⟨?_,hγ'⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hγ.2)]
    linarith only [hγ.1,h₂]
  exact ⟨hγ',(hs hi).1 hγ' hg (hs hi).2.le⟩

theorem crossing (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (h₁ : VerySoft γ₁) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ₁^2 ≤ 4*Λ) (he : γ₁ + ν₀ = -2) (h : Moderate b γ₁ ν₀) :
    ∃ q, Conclusions b γ₁ f C a L q (particles hf.slice hb.folded h₁) ∧
      Bounded q ∧ Robust b γ₁ f C a L q hf hb.folded := by
  obtain ⟨q,hq⟩ := critical hf hb h₁ hg hd he
  have hh : Relaxes q (equilibriumDensity (q 0)) := by rw [hq.initial]; exact hq.entropy
  have hu := hq.solution.regular
  have hr := bounded hu hh hb h₁ he h hg hd
  exact ⟨q,hq,hr,robust hu hq.initial hr hq.entropy hf hb h₁⟩

end Late
end Continuation
end FengWangKac.Boltzmann
