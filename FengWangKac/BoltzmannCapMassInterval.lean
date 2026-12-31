import FengWangKac.BoltzmannCapMassForward
import FengWangKac.BoltzmannCompactChaosFloor
import FengWangKac.BoltzmannHSEcrWindow

/-! # A common left neighborhood with uniform mass growth -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
open LocalMass.Interior
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}

open Partial Partial.Smoothing

theorem positive_ball (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∃ c₀ > (0:ℝ), ∀ t ≥ 0, LowerBall (u t) c₀ := by
  obtain ⟨c,A,h⟩ := CompactChaos.uniform_floor S φ hb
  have hc := (h 0 le_rfl).amplitude
  have ha := (h 0 le_rfl).exponent
  refine ⟨c*exp (-A*10^2),by positivity,fun t ht => ?_⟩
  filter_upwards [version_eq hl ht] with w hw
  intro hz
  refine le_trans ?_ (((h t ht).lower w).trans_eq hw)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (pow_le_pow_left₀ (norm_nonneg w) hz 2) (neg_nonpos.mpr ha.le))) hc.le

theorem scale_growth (hf : Density f) (ha : a ∈ Ioc (0:ℝ) 1) (hκ : 0 < κ)
    (hj : κ < j) (hs : ∀ ρ ∈ Ioc (0:ℝ) 1, Scale f a κ j ρ) :
    Growth f 0 (a^j)⁻¹ j := by
  have ha' := ha.1
  intro r hr _ _
  rcases le_total r a with h|h
  · have hx := hs (r/a) ⟨by positivity,(div_le_one ha.1).mpr h⟩
    rw [Scale,mul_div_cancel₀ _ ha'.ne',Real.div_rpow hr.le ha'.le] at hx
    rw [inv_mul_eq_div]
    exact hx.trans (mul_le_of_le_one_left (by positivity) (Real.rpow_le_one ha'.le ha.2 hκ.le))
  have hle : peak f r ≤ 1 := peak_le fun x =>
    (le_abs_self _).trans (sample_unit hf (probe_cap hr) x)
  rw [inv_mul_eq_div]
  exact hle.trans ((one_le_div (by positivity : 0 < a^j)).mpr
    (Real.rpow_le_rpow ha'.le h (hκ.trans hj).le))

def Prepared (u : ℝ → Velocity → ℝ) (T κ ν₀ : ℝ) (n : ℕ) : Prop :=
  ∃ P δ : ℝ, 1 ≤ P ∧ 0 < δ ∧ ∀ ε > (0:ℝ), ∃ a ∈ Ioc (0:ℝ) 1,
    0 ≤ T-δ*a^ν₀ ∧ Window u T κ ν₀ a P δ ε n

def LeftGrowth (u : ℝ → Velocity → ℝ) (T j : ℝ) :=
  ∃ s ∈ Ico (0:ℝ) T, ∃ K > (0:ℝ), ∀ t ∈ Icc s T, Growth (u t) 0 K j

theorem regular_interval (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (he : κ = -(γ+ν₀)) (hκ : 0 < κ) (hj : κ < j)
    (π₁ : Powers κ ν₀ j) (hn : 0 < n) (hn' : j ≤ π₁.η*n)
    (hp : Prepared u T κ ν₀ n) : LeftGrowth u T j := by
  obtain ⟨P,δ,_,hδ,hw⟩ := hp
  obtain ⟨G,hG⟩ := charges hb hν
  obtain ⟨c₀,h₀,hF⟩ := positive_ball hl hb
  obtain ⟨c,C,hc,hC,hfr⟩ := Frozen.estimate hb hν h₀ (by norm_num : (1:ℝ) ≤ 128)
  obtain ⟨r₀,hr,hr'⟩ := threshold π₁ hb.exponent.1 hc hδ (nearCost γ G) C P
  have hr₀ := hr.1
  obtain ⟨a,ha,hT,hW⟩ := hw (r₀^j) (by positivity)
  have ha' := ha.1
  have hh := complete_interval hl hb hG hν he hκ hj hF hc hC hfr ha hn hn' hδ hT hW hr le_rfl hr'
  have ht : 0 ≤ T-δ*a^ν₀/2 := by linarith [show 0 < δ*a^ν₀ by positivity]
  refine ⟨_,⟨ht,sub_lt_self _ (by positivity)⟩,(a^j)⁻¹,by positivity,fun t h => ?_⟩
  exact scale_growth (hl.density _ (ht.trans h.1)) ha hκ hj (hh t h)

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
