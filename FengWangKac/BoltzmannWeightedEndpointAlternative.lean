import FengWangKac.BoltzmannWeightedEndpointClosed
import FengWangKac.BoltzmannCappedLossAlternative

/-! # The closed null set and the particle conclusion for a common global solution -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}
namespace WeightedEndpoint

open Fisher Fisher.PowerWeight
open Appendix.ClassicalUpgrade
open Fisher.LocalCap
open Fisher.LocalCap.Nested.Endpoint.Polynomial
open PolynomialLimit
variable {x : Velocity}
variable {S : Scheme b γ f}
variable (j₀ : ℕ)

open Partial Partial.Smoothing Terminal

/-- Includes the equality case at the upper end of the interval 0 < σ ≤ ν.
Uniform chaos reaches the first possible singular time, including that time. -/
theorem from_datum (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ + ν₀ < -2) (he : -2 ≤ γ+2*ν₀) :
    let Z := particles hf.slice hb.folded hγ
    ∃ u, FisherSolution b γ f u ∧ Relaxes u (equilibriumDensity f) ∧
      (∀ n, 2 ≤ n → WeakMaster b γ f C a (fun t => Z n t)) ∧
      IsClosed (singular u) ∧ volume (singular u) = 0 ∧
      (∀ E : Set ℝ, IsCompact E → E ⊆ smoothTimes u →
        ∃ M > (0:ℝ), ∀ t ∈ E, ∀ᵐ v, u t v ≤ M) ∧
      (∀ k : ℕ, ∀ T ≥ 0, ∃ H : ℝ → ℝ, Measurable H ∧ (∀ t, 0 < H t) ∧
        IntegrableOn H (Ioc 0 T) ∧ ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ x,
          Expected volume (gradientCost k (canonical (u t)) x ν₀) (H t) ∧
          Expected volume (potential k (u t) x (2+ν₀)) (H t)) ∧
      ((∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q Z ∧
          ∀ t ≥ 0, u t =ᵐ[volume] q t) ∨
        ∃ T, FiniteLife b γ f T ∧ T ∈ singular u ∧ (∃ n : ℕ, 0 < n ∧ ¬ LocalMass.Kato.Trace (u T) (-(γ+ν₀)) n) ∧
          (∀ m > -(γ+ν₀), ∀ K : ℝ, ∀ R > (0:ℝ), ∃ r ∈ Ioc (0:ℝ) R, ∃ x,
            K*r^m < ∫ v in Metric.closedBall x r, u T v) ∧
          (∀ M, ¬ (∀ᵐ v, u T v ≤ M)) ∧
          ClosedChaos Z u T ∧
          (∀ s ∈ Ioo 0 T, ∃ K > 0, ∀ n, 2 ≤ n → FiniteRate (Z n) u s
            (K*(1+log (n:ℝ))^4/n)) ∧
          Tendsto (ClosedChaos.peak T (entropyAt Z u)) atTop (𝓝 0) ∧
          ∀ j, 0 < j → Tendsto (ClosedChaos.peak T (marginalDistance Z u j)) atTop (𝓝 0)) := by
  intro Z
  obtain ⟨P⟩ := scheme_exists hf hb hγ hg hd hc.le
  obtain ⟨φ,u,hP⟩ := P.limit_exists
  have hv := version_limit hP
  refine ⟨_,hv.fisher_solution,hv.relaxes hb,?_,singular_closed hv hb,
    null_through_endpoint hv hb hc he, fun _ => compact_bound,
    fun k _ hT => joint k hv hb (by linarith [P.soft.1]) hT,?_⟩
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
  exact Or.inr ⟨T,he,CappedLoss.singular_at_lifespan hv hf hb hg hd hc.le he,
    CapMass.critical_obstruction hv hf hb hg hd rfl hk he,
    fun _ hm K _ hR => CapMass.concentration hv hf hb hg hd rfl hk he hm K hR,
    CapMass.unbounded hv hf hb hg hd rfl hk he,h,
    fun s hs => finite_before hP hf.slice hb hγ ((he.2 s hs.1).mpr hs.2),
    h.entropy he.1.le,fun _ hj => h.marginal he.1.le hj⟩

end WeightedEndpoint
end Continuation.Viscosity
end FengWangKac.Boltzmann
