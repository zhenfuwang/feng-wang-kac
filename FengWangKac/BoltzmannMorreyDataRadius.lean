import FengWangKac.BoltzmannMorreyDataOrder

/-! # Choose the spatial radius before the entropy tolerance -/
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

variable {π₁ : Powers κ ν₀ j}
namespace MorreyData
open Frozen.Portion
open Relaxation
variable {N₀ N₁ X₂ C₂ M₀ M₁ B₁ a₁ c₁ L₁ H₁ T₁ U₁ V₁ Z₀ : ℝ} {u₀ : ℝ → Velocity → ℝ} {k k₁ k₂ : ℕ}

/-- An a priori bound on the moment gives two estimates on the same interval.
The quadratic estimate has a constant independent of the moment bound. -/
def Propagation (b : Angular) (γ j τ W M X δ : ℝ) (w : Velocity) (N : ℕ) : Prop :=
  ∀ ⦃f : Velocity → ℝ⦄ ⦃S : Scheme b γ f⦄ ⦃φ : ℕ → ℕ⦄ ⦃u : ℝ → Velocity → ℝ⦄ ⦃T : ℝ⦄,
    S.Limit φ u → Growth f 0 W j →
    (∀ t ∈ Icc (0:ℝ) T, velocityL1 (u t) (thermal τ w) ≤ δ) →
    (∀ t ∈ Icc (0:ℝ) T, Expected volume (Relaxation.weight N (u t)) M) →
    ∀ t ∈ Icc (0:ℝ) T, Growth (u t) 0 X j ∧ Growth (u t) 0 (baseCost τ) 2

theorem radius (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D) (he : κ = -(γ+ν₀))
    (hκ : 2 ≤ κ) (hj : j ∈ Ioo κ 3) :
    ∃ N : ℕ, 0 < N ∧ ∀ ⦃τ : ℝ⦄, 0 < τ → ∀ (w : Velocity) (W M : ℝ),
      ∃ X > (0:ℝ), ∃ δ > (0:ℝ), Propagation b γ j τ W M X δ w N := by
  have hk : 0 < κ := by linarith
  have hν : ν₀ < 1 := by linarith only [hγ.1,he,hκ]
  obtain ⟨π₁⟩ := powers hk ⟨hb.exponent.1,hν⟩ hj
  obtain ⟨n,hn⟩ := exists_nat_gt (j/π₁.η)
  have hn₀ : 0 < n := by exact_mod_cast lt_trans (div_pos (hk.trans hj.1) π₁.position) hn
  have hn' : j ≤ π₁.η*n := by rw [mul_comm]; exact ((div_lt_iff₀ π₁.position).mp hn).le
  have hu := hj.1.trans hj.2
  obtain ⟨k,hk₀,hk'⟩ := choose_order hk hu n
  refine ⟨k+n,by omega,?_⟩
  intro τ hτ w W M
  obtain ⟨c₀,h₀,d,hd,hF⟩ := thermal_reserve hτ w
  obtain ⟨G,hG⟩ := charges hb hν
  obtain ⟨c,C,hc,hC,hfr⟩ := Frozen.Portion.estimate hb hν h₀ (by norm_num : (1:ℝ) ≤ 128)
  let B := baseCost τ
  have hB : 1 ≤ B := base_one hτ
  obtain ⟨r₀,hr,hr'⟩ := threshold π₁ hb.exponent.1 hc zero_lt_one (nearCost γ G) C (budget B 3 κ)
  have hr₀ := hr.1
  obtain ⟨a,⟨ha,hW⟩,ha'⟩ := (((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and
    (small_cost (sub_pos.mpr hj.1) zero_lt_one W)).and
      (hk' (M := M) hB (show 0 < r₀^j by positivity))).exists
  have hpos := ha.1
  refine ⟨(a^j)⁻¹,by positivity,min d (a^(3:ℝ)),by positivity,?_⟩
  intro f S φ u T hl hi hv hm
  have ho (t) (ht : t ∈ Icc (0:ℝ) T) : Growth (u t) a B 3 :=
    outer_growth (hl.density _ ht.1) hτ ha.1 ((hv _ ht).trans (min_le_right _ _))
  have hi' : Growth (u 0) 0 W j := by rwa [hl.initial]
  have hp := propagate hl hb hG hν he hk hj.1
    (fun t ht => hF (hl.density _ ht.1) ((hv _ ht).trans (min_le_left _ _)))
    hc hC hfr ha hn₀ hn' (fun t ht => ha' (hl.density _ ht.1) (ho _ ht) (hm _ ht))
    (prepare hi' ha hW) hr le_rfl hr'
  intro t ht
  exact ⟨scale_growth (hl.density _ ht.1) ha hk hj.1 (hp _ ht),
    quadratic ha hκ hj.1 hB (ho _ ht) (hp _ ht)⟩

end MorreyData
end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
