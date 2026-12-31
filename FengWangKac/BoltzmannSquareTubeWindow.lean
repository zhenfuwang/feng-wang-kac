import FengWangKac.BoltzmannSquareTubeCost

/-! # Sharp tube growth on the short packet windows -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.PacketsTest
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
open Appendix Relaxation
open Packets Matching
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}

theorem window_lower_of_flux {V : ℝ} (hγ : VerySoft γ)
    (hp : ∀ t ∈ Icc 0 T, PositiveDensity (u t)) (hm : ∀ t ∈ Icc 0 T, Measurable (u t))
    (hi₀ : ∀ t ∈ Icc 0 T, Integrable (Viscosity.difference (u t)) (full b γ).law)
    (hV : ∀ t ∈ Icc 0 T, (∫ v, ‖Q (full b γ) (u t) (u t) v‖) ≤ V)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1)
    (hq : LogSolution b γ q T c C a A L) (hq₀ : ∀ t ∈ Icc 0 T, u t =ᵐ[volume] q t)
    (he : DensityStart b γ q f T K B) (hd : Data (velocityLaw f)) :
    ∃ d > (0:ℝ), ∀ᶠ j in atTop, ∀ t ∈ Packets.window (Packets.scale j), ∀ U > (0:ℝ),
      SquareAt (full b γ) (u t) U → d*(Packets.scale j)^3/t ≤ U := by
  haveI := he.data.probability
  obtain ⟨α,M,hα,hM,hs⟩ := hd
  let B' := concentrationCost ν₀ D M
  let fee₀ := 2*V*B' + cap b γ L*B'^2
  have ha := tubeFactor_pos hb γ hα
  refine ⟨tubeFactor b γ α / (2*(|B'|+1)),by positivity,?_⟩
  filter_upwards [hs,scale_top.eventually (time_contained he.time),
    scale_top.eventually (he.early.concentration hb hγ hM),
    scale_top.eventually (eventually_ge_atTop (100:ℝ)),
    scale_top.eventually (tube_gain (M := M) hb hγ hα he.nonneg),
    scale_top.eventually (early_price ha fee₀)] with j hj ht hc hr hgain hs t hwin U hU hsq
  have hst := ht t hwin
  have heq := hq₀ t hst
  have hl : velocityLaw (u t) = velocityLaw (q t) :=
    withDensity_congr_ae (heq.mono fun _ hv => congrArg ENNReal.ofReal hv)
  have hh := hp t hst
  have hcl := he.early.close t hst
  have hx := hc hj.transverse hj.split.some t hwin
  rw [← hl] at hcl hx
  have h₁ := hgain t hwin _ _ hj (plain hh) hcl
  have hi := intensity_pos γ (scale_pos j)
  have ht' := time_bounds hwin
  have htime : t*intensity γ (Packets.scale j) ∈ Ioc (0:ℝ) 1 :=
    ⟨mul_pos ht'.1 hi,mul_le_one₀ ht'.2 hi.le (intensity_le hγ.nonpos (scale_one j))⟩
  have h₂ := radius_bound_of_flux hγ (hm t hst) (hi₀ t hst) (hV t hst)
    hh hb hν (hq.slice t hst) heq hr htime hU hsq hx
  exact price (by positivity : 0 < |B'|+1) (scale_pos j) hi ht'.1 (hs t hwin) (h₁.trans h₂)

theorem window_lower (hP : P.Limit φ u) (hp : ∀ t ≥ 0, PositiveDensity (u t))
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1)
    (hq : LogSolution b γ q T c C a A L) (hq₀ : q 0 = f)
    (he : DensityStart b γ q f T K B) (hd : Data (velocityLaw f)) :
    ∃ d > (0:ℝ), ∀ᶠ j in atTop, ∀ t ∈ Packets.window (Packets.scale j), ∀ U > (0:ℝ),
      SquareAt (full b γ) (u t) U → d*(Packets.scale j)^3/t ≤ U := by
  refine window_lower_of_flux (V := fluxPrice b γ f) P.soft (fun _ ht => hp _ ht.1)
    (fun _ ht => (hP.density _ ht.1).measurable) (fun _ ht => hP.difference_integrable ht.1)
    ?_ hb hν hq (fun _ ht => hP.agreement hq hq₀ ht) he hd
  intro t ht
  rw [← Viscosity.flux_eq]
  exact hP.flux_l1 ht.1

end Continuation.Fluctuation.PacketsTest
end FengWangKac.Boltzmann
