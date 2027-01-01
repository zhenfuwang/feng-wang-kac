import FengWangKac.BoltzmannCriticalStabilityStability
import FengWangKac.BoltzmannLogMorreyContinue

/-! # Ruling out a finite lifespan by closing a cubic mass bound -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
namespace CriticalStability
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open Partial Partial.Smoothing
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}

theorem growth_closed (hl : S.Limit φ u) (hs : 0 ≤ s) (ht : s < T)
    (hh : ∀ t ∈ Ioo s T, CapMass.Growth (u t) 0 K j) : CapMass.Growth (u T) 0 K j := by
  intro r hr hl' hu
  refine CapMass.peak_le fun x => ?_
  have h : LipschitzOnWith ⟨S.modulus,S.modulus_pos.le⟩
      (fun t => sample (CapMass.cap r) (u t) x) (Ici 0) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht s ht'
    rw [Real.dist_eq,Real.dist_eq]
    exact ((CapMass.probe_cap hr).sample_dist (hl.density _ ht) (hl.density _ ht') x).trans
      (hl.lipschitz ht ht')
  have ht' := h.continuousOn.continuousAt (Ici_mem_nhds (hs.trans_lt ht))
  refine le_of_tendsto (x := 𝓝[<] T) (ht'.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with t hu'
  exact (CapMass.sample_peak (hl.density _ (hs.trans hu'.1.le)) hr x).trans
    (hh t hu' r hr hl' hu)

theorem Stable.solvable (h : Stable b γ ν₀ κ I B N M R ε₀ V ε δ n₁ n₂ q₀)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (hf : Datum f C a₁ L)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ)
    (hp : AllCuts f κ I) (hi : ∀ r ∈ Ioc (0:ℝ) R, Light f r κ ε₀ n₁)
    (hm : moment (2*(n₂+6)) f ≤ N) (hv : velocityL1 f (q₀ 0) ≤ δ) :
    ∀ T > (0:ℝ), Solvable b γ f T := by
  rcases Terminal.lifespan hf hb S.soft with h₀|⟨s,hs⟩
  · exact h₀
  exfalso
  have hκ : κ < 3 := by linarith only [he,hb.exponent.1,S.soft.1]
  have h₀ := half_pos hs.1
  have h₁ := half_lt_self hs.1
  let X := SharpCooling.upper ν₀ κ V (s/2)
  have hx : 0 ≤ X := le_trans (Real.rpow_nonneg
    (mul_nonneg (half_pos (SharpCooling.power_pos hb.exponent.1 hκ)).le h₀.le) _) (le_max_right _ _)
  refine CapMass.no_power hl hf hb hg hd he hk hs hκ _
    (growth_closed hl h₀.le h₁ (K := π*4/3*X) ?_)
  intro t ht
  have ht' := h₀.trans ht.1
  obtain ⟨q,_,_,_,_,_,h₁,hq⟩ := (hs.2 t ht').mpr ht.2
  have hu := (h hl hq h₁ hp hi hm hv).1.smoothing t ⟨ht',le_rfl⟩
  refine CapMass.of_bounded (hl.density t ht'.le) ?_ hx le_rfl
  filter_upwards [hl.agreement hq h₁ (right_mem_Icc.mpr ht'.le)] with v heq
  exact heq.trans_le ((hu v).trans (SharpCooling.upper_anti hb.exponent.1 hκ h₀ ht.1.le))

end CriticalStability
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
