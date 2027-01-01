import FengWangKac.BoltzmannCapMassDamping

/-! # Uniform local costs and exterior potentials for variable kinetic powers -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace ApproximationCaps
open CapMass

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
variable {b₁ b' : Angular} {β₁ : ℝ → ℝ} {ν₁ l₁ D₁ c₁ C₁ G₁ N₁ j₁ θ₁ : ℝ}
variable {π₁ : Powers κ ν₀ j} {π₂ : Powers κ ν₁ j}

open Appendix.ClassicalUpgrade.HigherOrder

theorem near_mono (hγ : VerySoft γ) (he : γ ≤ γ') (hG : 0 ≤ G) :
    nearCost γ' G ≤ nearCost γ G := by
  have ht (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 1) (s : ℝ) :
      r^(γ'+s) ≤ r^(γ+s) :=
    Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 (by linarith)
  unfold nearCost slowCost series CapMass.shellCost
  apply add_le_add
  · refine div_le_div₀ (by positivity) ?_
      (sub_pos.mpr (Appendix.ClassicalUpgrade.HigherOrder.ratio_lt (by linarith [hγ.1])))
      (sub_le_sub_left (ht (1/2) (by norm_num) 3) _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (ht (1/8) (by norm_num) 1) hG) (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (ht (1/4) (by norm_num) 1) hG) (by positivity)

theorem loosen (hf : Density f) (hp : Expected volume (outer f x κ r) P)
    (hr : 0 < r) (he : η ≤ κ) (hh : 0 ≤ η) :
    Expected volume (outer f x η r) (P+1) := by
  have H : Expected volume f 1 := ⟨hf.integrable,hf.mass.le⟩
  refine (hp.add H).mono ((LocalMass.Interior.kernel_meas hf x η).indicator
    measurableSet_closedBall.compl) (outer_nonneg hf _ _ _) ?_
  intro v
  by_cases hv : v ∈ (closedBall x r)ᶜ
  · have hn : 0 < ‖v-x‖ := hr.trans (by simpa [mem_closedBall,dist_eq_norm] using hv)
    rw [outer,outer,indicator_of_mem hv,indicator_of_mem hv,
      LocalMass.Interior.kernel,LocalMass.Interior.kernel]
    rcases le_total ‖v-x‖ 1 with hu | hu
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hn hu (neg_le_neg he)) (hf.nonneg v)) (hf.nonneg v)
    exact le_add_of_nonneg_of_le (by have := hf.nonneg v; positivity)
      (mul_le_of_le_one_right (hf.nonneg v) (Real.rpow_le_one_of_one_le_of_nonpos hu (by linarith)))
  simpa only [outer,indicator_of_notMem hv,zero_add] using
    (show 0 ≤ f v from hf.nonneg v)

theorem near_contact (hi : Integrable (CapMass.test f x (a*ρ)) (full b γ').law)
    (hf : Density f) (hb : Charges b ν₀ G) (hγ : VerySoft γ) (hγ' : VerySoft γ')
    (hgg : γ ≤ γ') (he : -(γ'+ν₀) ≤ κ)
    (ha : a ∈ Ioc (0:ℝ) 1) (hp : Placement ρ R K A L Y) (hs : Scale f a κ j R)
    (hx : AtPeak f (a*ρ) x) :
    (a*ρ)^ν₀ * CapMass.drift b γ' f x (a*ρ) (localPairs x L (a*ρ)) ≤
      nearCost γ G * L^6 * (R^j/ρ^κ) * sample (CapMass.cap (a*ρ)) f x := by
  have hr := mul_pos ha.1 hp.small.1
  have hG := zero_le_one.trans hb.size
  have hN := nearCost_nonneg hγ hG
  have hZ := CapMass.cap_nonneg hf (a*ρ) x
  have hρ : a*ρ ≤ 1 := (mul_le_of_le_one_right ha.1.le hp.small.2).trans ha.2
  have hP := Real.rpow_le_rpow_of_exponent_ge hr hρ he
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_nonneg hr.le ν₀)).trans
    ((scaled_local hi hf hb hγ' hr hp.local_large hx rfl).trans ?_)
  refine mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_right (near_mono hγ hgg hG) (by positivity))
    ?_ (div_nonneg hZ (by positivity)) (by positivity)) hZ
  exact (div_le_div_of_nonneg_left hZ (by positivity) hP).trans
    (contact_ratio hf ha.1 hp.small.1 hp.previous.1 hs x)

end ApproximationCaps
end FengWangKac.Boltzmann.Continuation.Viscosity
