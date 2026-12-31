import FengWangKac.BoltzmannCapMassCriterion

/-! # A terminal concentration alternative for general data -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Terminal
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}

open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix

/-- The same global weak reference witnesses the closed interval chaos
estimates and the loss of every subcritical mass bound at a finite
maximal time. The second case is a necessary condition for breakdown. -/
theorem concentration_alternative (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ + ν₀ ≤ -2) :
    let Z := particles hf.slice hb.folded hγ
    ∃ u, FisherSolution b γ f u ∧ Relaxes u (equilibriumDensity f) ∧
      (∀ n, 2 ≤ n → WeakMaster b γ f C a (fun t => Z n t)) ∧
      ((∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q Z ∧
          ∀ t ≥ 0, u t =ᵐ[volume] q t) ∨
        ∃ T, FiniteLife b γ f T ∧ (∃ n : ℕ, 0 < n ∧ ¬ LocalMass.Kato.Trace (u T) (-(γ+ν₀)) n) ∧
          (∀ m > -(γ+ν₀), ∀ K : ℝ, ∀ R > (0:ℝ), ∃ r ∈ Ioc (0:ℝ) R, ∃ x,
            K*r^m < ∫ v in Metric.closedBall x r, u T v) ∧
          (∀ M, ¬ (∀ᵐ v, u T v ≤ M)) ∧
          ClosedChaos Z u T ∧
          (∀ s ∈ Ioo 0 T, ∃ K > 0, ∀ n, 2 ≤ n → FiniteRate (Z n) u s
            (K*(1+log (n:ℝ))^4/n)) ∧
          Tendsto (ClosedChaos.peak T (entropyAt Z u)) atTop (𝓝 0) ∧
          ∀ j, 0 < j → Tendsto (ClosedChaos.peak T (marginalDistance Z u j)) atTop (𝓝 0)) := by
  intro Z
  obtain ⟨P⟩ := scheme_exists hf hb hγ hg hd hc
  obtain ⟨φ,u,hP⟩ := P.limit_exists
  have hv := version_limit hP
  refine ⟨_,hv.fisher_solution,hv.relaxes hb,?_,?_⟩
  · intro n hn
    simp only [Z,particles,dif_pos hn]
    exact hf.slice.datum.weak_master hn hb.folded hγ.1.le hγ.nonpos
  have hk : 2 ≤ -(γ+ν₀) := by linarith
  rcases lifespan hf hb hγ with he|⟨T,he⟩
  · left
    apply (CapMass.slice_iff hv hf hb hg hd rfl hk).mp
    intro T hT
    obtain ⟨q,_,K,_,_,_,hi,hq⟩ := he T hT
    have ht := right_mem_Icc.mpr hT.le
    exact ⟨K,(hv.agreement hq hi ht).mono fun _ hv' =>
      hv'.trans_le ((hq.slice _ ht).bounds.upper_const _)⟩
  have h := through_first_loss hP hf.slice hb hγ he
  exact Or.inr ⟨T,he,CapMass.critical_obstruction hv hf hb hg hd rfl hk he,
    fun _ hm K _ hR => CapMass.concentration hv hf hb hg hd rfl hk he hm K hR,
    CapMass.unbounded hv hf hb hg hd rfl hk he,h,
    fun s hs => finite_before hP hf.slice hb hγ ((he.2 s hs.1).mpr hs.2),
    h.entropy he.1.le,fun _ hj => h.marginal he.1.le hj⟩

end Continuation.Terminal
end FengWangKac.Boltzmann
