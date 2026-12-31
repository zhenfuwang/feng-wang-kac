import FengWangKac.BoltzmannHSUkLimit

/-! # Uniform global continuation on a neighborhood of the critical exponent -/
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
variable {γs : ℕ → ℝ}

theorem subsequence_bound (h : ∀ n, Datum (seq n) C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D)
    (h₁ : VerySoft γ₁) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ₁^2 ≤ 4*Λ)
    (hc : γ₁+ν₀ = -2) (ht : Tendsto γs atTop (𝓝 γ₁))
    (hs : ∀ n, VerySoft (γs n))
    (ha : ∀ n, ∃ Λ, Fisher.SphereGap (unfolded b) Λ ∧ (γs n)^2 ≤ 4*Λ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ M > (0:ℝ), ∀ᶠ n in atTop,
      Damping.TerminalBound b (γs (φ n)) (seq (φ n)) M := by
  obtain ⟨φ,hφ,f,hf,hf'⟩ := compact_initial h
  obtain ⟨q,hq₀,hq,hr,he⟩ := hf.critical_reference hb h₁ hg hd hc
  rw [← hq₀] at hf'
  obtain ⟨k,hk⟩ := global_perturbation hq hr he.2 hb h₁ (h 0).amplitude
    (L^2 * moment 2 (bell C a))
  obtain ⟨M,hM,hm⟩ := hk (moment (2*(k+6)) (bell C a))
  obtain ⟨δ,hδ,hc⟩ := hm 1 zero_lt_one
  have hs' : Tendsto γs atTop (𝓝[Ioc (-3:ℝ) (-2)] γ₁) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hs⟩
  refine ⟨φ,hφ,M,hM,?_⟩
  filter_upwards [(hs'.comp hφ.tendsto_atTop).eventually hc,
    hf'.eventually (gt_mem_nhds hδ)] with n hn hh
  obtain ⟨Λ,hg,hd⟩ := ha (φ n)
  have hi := h (φ n)
  obtain ⟨u,_,hu,hu'⟩ := hn hi (hs (φ n)) hg hd le_rfl
    (Damping.datum_information hi) (Damping.datum_moment hi (by omega)) (le_of_lt hh)
  intro τ c C a A L w hw h₀
  obtain ⟨_,_,_,_,_,hw'⟩ := hu.solution.regular τ hw.time
  rw [regular_unique hw hw' hb.folded (hs (φ n))
    (h₀.trans hu.initial.symm) (right_mem_Icc.mpr hw.time)]
  exact (hu' τ hw.time).2

theorem uniform_terminal (hb : PowerAngles b β ν₀ (π/2) l D)
    (h₁ : VerySoft γ₁) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ₁^2 ≤ 4*Λ)
    (hc : γ₁+ν₀ = -2) (C a L : ℝ) :
    ∃ d > (0:ℝ), ∃ M > (0:ℝ), ∀ ⦃γ : ℝ⦄ ⦃f : Velocity → ℝ⦄,
      Datum f C a L → VerySoft γ → |γ-γ₁| ≤ d →
      (∃ Λ, Fisher.SphereGap (unfolded b) Λ ∧ γ^2 ≤ 4*Λ) →
      Damping.TerminalBound b γ f M := by
  by_contra! hn
  choose γs seq hf hs ht ha hu using
    (fun n : ℕ => hn (stepSize 1 n) (stepSize_range zero_lt_one n).1
      ((n:ℝ)+1) (by positivity))
  have hh : Tendsto γs atTop (𝓝 γ₁) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (Real.norm_eq_abs _).trans_le (ht n)) (stepSize_limit 1)
  obtain ⟨φ,hφ,M,hM,hm⟩ := subsequence_bound hf hb h₁ hg hd hc hh hs ha
  obtain ⟨n,hn,h₀⟩ := (hm.and ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).eventually
    (eventually_ge_atTop M))).exists
  refine hu (φ n) ?_
  intro τ c C a A L u hu h₀u y
  exact (hn hu h₀u y).trans (h₀.trans (le_add_of_nonneg_right zero_le_one))

end Late
end Continuation
end FengWangKac.Boltzmann
