import FengWangKac.BoltzmannLogMorreyRadius
import FengWangKac.BoltzmannCapMassExclusion

/-! # A strict improvement of the pressure ceiling under a small weighted cap bound -/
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
namespace LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}

open CriticalBand

/-- The returned power growth need only hold on the single terminal slice.
The improvement in the pressure bound is uniform over the entire interval. -/
def Refines (b : Angular) (γ κ τ I B c₀ ε : ℝ) (n : ℕ) : Prop :=
  ∀ ⦃f : Velocity → ℝ⦄ ⦃S : Scheme b γ f⦄ ⦃φ : ℕ → ℕ⦄ ⦃u : ℝ → Velocity → ℝ⦄
    ⦃T a : ℝ⦄ ⦃w : Velocity⦄, S.Limit φ u → 0 < T → a ∈ Ioc (0:ℝ) 1 →
    AllCuts f κ I → (∀ t ∈ Icc (0:ℝ) T, AllCuts (u t) κ B) →
    (∀ t ∈ Icc (0:ℝ) T, Reservoir (u t) c₀) →
    (∀ t ∈ Icc (0:ℝ) T, velocityL1 (u t) (thermal τ w) ≤ a^(3:ℝ)) →
    (∀ t ∈ Icc (0:ℝ) T, ∀ r ∈ Ioc (0:ℝ) a, Light (u t) r κ ε n) →
    AllCuts (u T) κ (B-1) ∧ ∃ j > κ, ∃ X, CapMass.Growth (u T) 0 X j

theorem refinement (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hI : 1 ≤ I) (hτ : 0 < τ) (h₀ : 0 < c₀) :
    ∃ B ≥ I+1, ∃ n : ℕ, ∃ ε > (0:ℝ), Refines b γ κ τ I B c₀ ε n := by
  have hν : ν₀ < 1 := by linarith only [hγ.1,hk,he]
  have hκ : κ < 3 := by linarith only [hγ.1,hb.exponent.1,he]
  have hk' : 0 < κ := by linarith
  obtain ⟨j,hj,π₁,n,hn,hn'⟩ := CapMass.index_exists hk' hκ ⟨hb.exponent.1,hν⟩
  let P := allowance κ τ I
  let B := improved P j κ + 1
  have hB : I+1 ≤ B := by
    have hp : I ≤ P := allowance_ge κ τ hI
    unfold B improved CapMass.total
    linarith only [hp,invCost_nn (by norm_num : (0:ℝ) ≤ 128) hj.1]
  have hB' : 1 ≤ B := by linarith
  obtain ⟨G,hG⟩ := charges hb hν
  obtain ⟨δ,hδ,hwin⟩ := uniform_window hγ hb hG hν hk hκ.le he hB'
  obtain ⟨c,C,hc,hC,hfr⟩ := Frozen.Portion.estimate hb hν h₀ (by norm_num : (1:ℝ) ≤ 128)
  obtain ⟨r₀,hr₀,hready⟩ := CapMass.threshold π₁ hb.exponent.1 hc hδ (CapMass.nearCost γ G) C P
  have hpos := hr₀.1
  refine ⟨B,hB,n,r₀^j,by positivity,?_⟩
  intro f S φ u T a w hl hT ha hi hcuts hF hv hlight
  obtain ⟨r,hr,hT',he'⟩ := match_time hT hδ ha.1 hb.exponent.1
  have hr' : r ∈ Ioc (0:ℝ) 1 := ⟨hr.1,hr.2.trans ha.2⟩
  have hw := hwin (T := T) hl (fun t ht => (hcuts t ht).mass (hl.density _ ht.1) hk' hB')
  have hd : 0 ≤ T-δ*r^ν₀ := sub_nonneg.mpr hT'
  have hctrl (t) (ht : t ∈ Icc (0:ℝ) T) : CapMass.Control (u t) κ r P (r₀^j) n :=
    ⟨fun x => (start_budget hl hk' hκ ha hτ hi hw hv hr.1 he' ht).outer
      (hl.density _ ht.1) hk' hr.1 le_rfl x,hlight t ht r hr⟩
  have hs := CapMass.MorreyData.wait_interval hl hb hG hν he hk' hj.1 hF hc hC hfr
    hr' hn hn' hδ hd (fun t ht => hctrl t ⟨hd.trans ht.1,ht.2⟩)
    hr₀ le_rfl hready T (right_mem_Icc.mpr (sub_le_self _
      (half_pos (mul_pos hδ (Real.rpow_pos_of_pos hr.1 _))).le))
  have hD := hl.density T hT.le
  refine ⟨?_,j,hj.1,_,CapMass.scale_growth hD hr' hk' hj.1 hs⟩
  rw [show B-1 = improved P j κ by unfold B; ring]
  exact improve hD hk' hj.1 hr.1 (hctrl T (right_mem_Icc.mpr hT.le)) hs

end LogMorrey
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
