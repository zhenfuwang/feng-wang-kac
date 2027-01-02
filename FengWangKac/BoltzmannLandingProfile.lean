import FengWangKac.BoltzmannLandingInstant

/-! # Uniform concentration estimates above a terminal pressure threshold -/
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
namespace Landing
open Fisher.LocalCap
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O : Orthogonal} {ζ σ' σ₁' σ₂' : Direction} {o z' : Velocity}
local notation "spd" => Boltzmann.speed

def Profile (u : ℝ → Velocity → ℝ) (s T κ Z V H : ℝ) :=
  ∀ t ∈ Icc s T, ∀ R > (0:ℝ), ∀ y, H ≤ pressure (u t) R κ y →
    mass (u t) y (R/Z/2) ≤ V * guard (u t) y R

theorem pressure_bound (hf : Density f) (hk : 0 < κ) (ha : 0 < a) (hR : a ≤ R)
    (x : Velocity) : pressure f R κ x ≤ a^(-κ) := by
  rw [pressure,← one_mul (a^(-κ)),← hf.mass,← integral_mul_const]
  exact integral_mono (cut_int hf hk (ha.trans_le hR) x) (hf.integrable.mul_const _)
    fun w => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ha (hR.trans (le_max_left _ _)) (neg_nonpos.mpr hk.le))
      (hf.nonneg w)

theorem Fit.profile (h : Fit n l D G ν₀ J Q A)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hk : 0 < κ) (he : κ = -(γ+ν₀)) (hν : ν₀ < 1)
    (hm : ∀ t ∈ Icc s T, Mass (u t) κ K) (hs : 0 ≤ s) (hs' : s < s₀)
    (hw : Window u κ ν₀ τ B s T) (hB : 1 ≤ B)
    (hδ : 0 < δ) (hδ' : δ ≤ τ) (hc : coefficient γ G ν₀ κ K * spread B κ * δ ≤ 1/64)
    (hX : Margin l D G ν₀ κ (spread B κ) X)
    (hd : exp (-(damp l ν₀/4*δ*A^ν₀)) ≤ 1/J^2) :
    ∃ H ≥ (1:ℝ), Profile u s₀ T κ (A*J) (budgetMass X l D ν₀ / J^2) H := by
  obtain ⟨a,ha,ha'⟩ := (eventually_mem_nhdsWithin.and
    (small_cost hb.exponent.1 (sub_pos.mpr hs') δ)).exists
  change 0 < a at ha
  obtain ⟨H,hH,hh⟩ := threshold h.pos.1 γ G ν₀ κ K A
  have h₀ := boost_pos κ
  have h₁ : 0 < boost κ * B := by positivity
  refine ⟨max (1+a^(-κ)) (H*(boost κ*B)),le_trans
    (le_add_of_nonneg_right (by positivity)) (le_max_left _ _),?_⟩
  intro t ht R hR y hy
  obtain ⟨hu,hp⟩ := max_le_iff.mp hy
  have hR' : R ≤ a := by
    by_contra! hh'
    have h₂ := pressure_bound (hm t ⟨hs'.le.trans ht.1,ht.2⟩).density hk ha hh'.le y
    linarith
  have ht₀ : s + δ*R^ν₀ ≤ t := by
    have h₂ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR.le hR' hb.exponent.1.le) hδ.le
    linarith only [h₂,ha',ht.1]
  let P := (1+pressure (u t) R κ y)/(boost κ*B)
  have hp' : H ≤ P := (le_div_iff₀ h₁).mpr (by linarith)
  obtain ⟨hj,hq,hA⟩ := h.pos
  exact h.instant hl hb hg hk he hν hm hs hw hB hδ hδ' hc hX
    (by positivity : 0 < R/(A*J)) (by field_simp) ht.2 ht₀
    (show 1+pressure (u t) R κ y = boost κ*B*P from (mul_div_cancel₀ _ h₁.ne').symm)
    (hh P hp') hd

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
