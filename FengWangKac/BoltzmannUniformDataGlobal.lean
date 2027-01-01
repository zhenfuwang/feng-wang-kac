import FengWangKac.BoltzmannUniformDataEntry
import FengWangKac.BoltzmannWeakNeighborhoodEntry

/-! # A common strictly supercritical interval without initial Fisher or peak bounds -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.Cooling.UniformData
open ThermalTail
open HighTail (index index_mem)
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open Relaxation
variable {u₀ : ℝ → Velocity → ℝ} {a₃ C₃ a₄ B₀ B₁ M₀ M₁ T₂ L₂ U₁ χ₀ : ℝ}
open Partial.SharpPeak
variable {m₂ j₀ n₀ n₁ : ℕ} {u₁ : ℝ → Velocity → ℝ}
variable {d₃ d₄ d₅ r₁ r₂ τ₃ t₃ V₁ V₂ : ℝ}
variable {γ₂ γ₃ I₀ J₀ J₁ M₂ c₃ d₆ : ℝ} {j₁ m₃ i₀ i₁ : ℕ}
open Neighborhood (power_mono prices_common rate_uniform)

theorem global (h₀ : VerySoft γ₀) (h₂ : VerySoft γ₂) (hle : γ₀ ≤ γ₂)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hc : γ₀+ν₀ < -2)
    (hp : 3 < P*(3+γ₀+ν₀)) (hq : P*(3+γ₂) < 3)
    (hα : 1-P*(1+γ₀/3) < α) (hu : 3*α < ν₀*P)
    (hc' : 0 < c₀) (ha : 0 < A₀) (hτ : 0 < τ) (w : Velocity) :
    ∃ n : ℕ, ∀ W₀ N₀ : ℝ, ∃ m : ℕ, ∀ N₁ : ℝ,
      ∃ d > (0:ℝ), ∃ X ≥ (1:ℝ), ∃ M > (0:ℝ),
      ∀ ⦃γ Λ C a L : ℝ⦄ ⦃f : Velocity → ℝ⦄ (hf : Datum f C a L) (hγ : VerySoft γ),
        γ ∈ Icc γ₀ γ₂ → γ+ν₀ < -2 → -2-d ≤ γ+ν₀ →
        Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
        (∀ v, bell c₀ A₀ v ≤ f v) → SameMoments f (thermal τ w) →
        HighTail.Weak f P 1 W₀ → moment (2*(n+6)) f ≤ N₀ → moment (2*(m+6)) f ≤ N₁ →
        ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded hγ) ∧
          (∀ t ≥ 0, Decay (q t) P X) ∧
          ∀ t > 0, ∀ v, q t v ≤ max M ((α/2*t)^(-α⁻¹)) := by
  have hP : 0 < P := pos_of_mul_pos_left (by linarith only [hp] : 0 < P*(3+γ₀+ν₀))
    (by linarith only [h₀.1,hb.exponent.1])
  have hq₀ : P*(3+γ₀) < 3 :=
    (mul_le_mul_of_nonneg_left (by linarith only [hle]) hP.le).trans_lt hq
  obtain ⟨_,h⟩ := ThermalTail.range h₀ hb hc hp hq₀
  have hν : ν₀ < 1 := by linarith only [h₀.1,hc]
  obtain ⟨i,hi⟩ := lifespan h₀ h₂ hle hb hc hp hq hα hu
  obtain ⟨n,hn⟩ := entry h₀ hb hν hc' ha h.high hτ w
  refine ⟨max i n,fun W₀ N₀ => ?_⟩
  obtain ⟨X,hX,T,hT,M,hM,hs⟩ := hi W₀ N₀
  obtain ⟨m,hm⟩ := hn X hX T hT N₀
  let U := max M ((α/2*T)^(-α⁻¹))
  have hU : 0 < U := hM.trans_le (le_max_left _ _)
  refine ⟨m,fun N₁ => ?_⟩
  obtain ⟨d,hd,Z,hZ,hz⟩ := hm N₁ U hU
  let Y := max X (Z^(P-1))
  have hY : 1 ≤ Y := hX.trans (le_max_left _ _)
  refine ⟨d,hd,Y,hY,max M Z,hM.trans_le (le_max_left _ _),?_⟩
  intro γ Λ C a L f hf hγ hge hcrit hδ hg hsq hfloor he hw hN hN'
  obtain ⟨q,c,C',a',A,L',hq₀,hq',hw',hu'⟩ := hs hf hge hcrit hg hsq hw
    (moment_below hf.slice hN (le_max_left _ _))
  have ht := hz ⟨hge.1,hγ.2⟩ hg hsq hq' (by rwa [hq₀])
    (by rw [hq₀]; exact moment_below hf.slice hN (le_max_right _ _)) hw'
    (by rwa [hq₀]) (by rwa [hq₀]) (hu' T (right_mem_Ioc.mpr hT.1)) hcrit hδ
  obtain ⟨q',hr,hc'',hh,hl⟩ := restart hf hb hγ hg hsq hq' hq₀ ht
  refine ⟨q',hr,hc'',?_,?_⟩
  · intro t ht' V hV
    rcases le_total t T with htl|htl
    · rw [hh (show t ∈ Icc 0 T from ⟨ht',htl⟩)]
      exact (hw' t ⟨ht',htl⟩ V hV).trans (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (by positivity))
    obtain ⟨_,_,_,_,hq''⟩ := hc''.solution t ht'
    have hf' := density (hq''.slice _ (right_mem_Icc.mpr ht'))
    exact Neighborhood.nearby h.high hY hf' hZ (le_max_right _ _) hf'.integrable
      (hl t htl) (by simp [velocityL1]; positivity) hV le_rfl
  intro t ht' v
  rcases le_total t T with htl|htl
  · rw [hh (show t ∈ Icc 0 T from ⟨ht'.le,htl⟩)]
    exact (hu' t ⟨ht',htl⟩ v).trans (max_le_max (le_max_left _ _) le_rfl)
  exact (hl t htl v).trans ((le_max_right _ _).trans (le_max_left _ _))

end BalanceTail.Cooling.UniformData
end FengWangKac.Boltzmann.Continuation.Viscosity
