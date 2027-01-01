import FengWangKac.BoltzmannTailRegularityWindow

/-! # From mass bounds above one radius to uniform growth down to zero -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace TailRegularity
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade hiding sample
open CapMass
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {k : ℕ} {j κ c₀ : ℝ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}
variable {e e' σ : Direction} {L₀ V W : Frame} {H₀ : Velocity → ℝ}
open Partial Partial.Smoothing

theorem gain (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hτ : 0 < τ) (hK : 1 ≤ K) (hm : κ < m)
    (hj : j ∈ Ioo κ 3) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ d > (0:ℝ), ∀ T ≥ τ, Growth (u T) a K m →
      0 ≤ T-d ∧ ∀ t ∈ Icc (T-d) T, Growth (u t) 0 (a^j)⁻¹ j := by
  have ha : 0 < κ := by linarith
  have h₁ : ν₀ ∈ Ioo (0:ℝ) 1 := ⟨hb.exponent.1,by linarith [S.soft.1]⟩
  obtain ⟨π₁⟩ := CapMass.powers ha h₁ hj
  obtain ⟨n,hn⟩ := exists_nat_gt (j/π₁.η)
  have hn' : 0 < n := by
    exact_mod_cast (lt_trans (div_pos (ha.trans hj.1) π₁.position) hn)
  have hy : j ≤ π₁.η*n := by
    rw [mul_comm]
    exact ((div_lt_iff₀ π₁.position).mp hn).le
  obtain ⟨P,δ,_,hδ,hw⟩ := prepare hl hb he hk hτ hK hm n
  obtain ⟨G,hG⟩ := LocalMass.charges hb h₁.2
  obtain ⟨c₀,h₀,hF⟩ := CapMass.positive_ball hl hb
  obtain ⟨c,C,hc,hC,hfr⟩ := Frozen.estimate hb h₁.2 h₀ (by norm_num : (1:ℝ) ≤ 128)
  obtain ⟨r₀,hr,hr'⟩ := CapMass.threshold π₁ hb.exponent.1 hc hδ (CapMass.nearCost γ G) C P
  have hr₀ := hr.1
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,hw (r₀^j) (by positivity)] with a ha' h
  have hap := ha'.1
  refine ⟨δ*a^ν₀/2,by positivity,fun T hT ht => ?_⟩
  obtain ⟨hs,hW⟩ := h T hT ht
  have hh := complete_interval hl hb hG h₁.2 he ha hj.1 hF hc hC hfr ha' hn' hy
    hδ hs hW hr le_rfl hr'
  have hs' : 0 ≤ T-δ*a^ν₀/2 := by linarith only [hs,show 0 < δ*a^ν₀ by positivity]
  exact ⟨hs',fun t h' =>
    scale_growth (hl.density _ (hs'.trans h'.1)) ha' ha hj.1 (hh t h')⟩

end TailRegularity
end FengWangKac.Boltzmann.Continuation.Viscosity
