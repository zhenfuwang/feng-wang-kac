import FengWangKac.BoltzmannHSEcpVariation

/-! # Uniform control by the truncated inverse moment -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ : ℝ}
open CapMass
namespace Kato

variable {j k N : ℕ} {d₀' K₀ K₁ R₁ ξ₁ : ℝ}
open Interior
def pressure (f : Velocity → ℝ) (a κ : ℝ) (x : Velocity) :=
  ∫ v, Interior.cut f x κ a v

def Budget (f : Velocity → ℝ) (a κ P : ℝ) : Prop :=
  ∀ x, pressure f a κ x ≤ P

theorem Budget.outer (hh : Budget f a κ P) (hf : Density f) (hk : 0 < κ) (ha : 0 < a)
    (h : a ≤ r) (x : Velocity) :
    Expected volume (CapMass.outer f x κ r) P := by
  have hp : Expected volume (Interior.cut f x κ a) P := ⟨cut_int hf hk ha x,hh x⟩
  refine hp.mono ((Interior.kernel_meas hf x κ).indicator measurableSet_closedBall.compl)
    (CapMass.outer_nonneg hf x κ r) ?_
  intro v
  by_cases hv : v ∈ closedBall x r
  · rw [CapMass.outer,indicator_of_notMem (notMem_compl_iff.mpr hv)]
    exact cut_nn hf _ _ _ _
  rw [CapMass.outer,indicator_of_mem (mem_compl hv),Interior.kernel,Interior.cut]
  rw [mem_closedBall,dist_eq_norm] at hv
  rw [max_eq_right (h.trans (le_of_not_ge hv))]

theorem Budget.cap (hh : Budget f a κ P) (hf : Density f) (hk : 0 < κ) (ha : 0 < a)
    (h : a ≤ r) (x : Velocity) :
    sample (CapMass.cap r) f x ≤ P*r^κ := by
  have hr := ha.trans_le h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hh x) (Real.rpow_nonneg hr.le κ))
  rw [pressure,← integral_mul_const]
  refine integral_mono ((probe_cap hr).int hf x) ((cut_int hf hk ha x).mul_const _) ?_
  intro v
  dsimp only
  rcases le_total r ‖v-x‖ with hv|hv
  · rw [CapMass.cap_zero hr hv,zero_mul]
    exact mul_nonneg (cut_nn hf _ _ _ _) (by positivity)
  refine (mul_le_of_le_one_left (hf.nonneg v) (cap_mem _ _).2).trans ?_
  rw [Interior.cut,mul_assoc]
  exact le_mul_of_one_le_right (hf.nonneg v) (by
    rw [Real.rpow_neg (ha.trans_le (le_max_left _ _)).le,← div_eq_inv_mul]
    exact (one_le_div (by positivity)).mpr
      (Real.rpow_le_rpow (by positivity) (max_le h hv) hk.le))

theorem pressure_lip (hl : S.Limit φ u) (hk : 0 < κ) (ha : 0 < a) (y : Velocity) :
    LipschitzOnWith ⟨a^(-κ)*S.modulus,mul_nonneg (by positivity) S.modulus_pos.le⟩
      (fun t => pressure (u t) a κ y) (Ici 0) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rw [Real.dist_eq,Real.dist_eq]
  change _ ≤ a^(-κ)*S.modulus*_
  rw [mul_assoc,pressure,pressure,← integral_sub (cut_int (hl.density s hs) hk ha y)
    (cut_int (hl.density t ht) hk ha y)]
  refine (abs_integral_le_integral_abs).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (hl.lipschitz hs ht) (Real.rpow_nonneg ha.le _)))
  rw [velocityL1,← integral_const_mul]
  refine integral_mono ((cut_int (hl.density s hs) hk ha y).sub
    (cut_int (hl.density t ht) hk ha y)).abs
    (((hl.density s hs).integrable.sub (hl.density t ht).integrable).abs.const_mul _) ?_
  intro v
  dsimp only
  rw [Interior.cut,Interior.cut,← sub_mul,abs_mul,mul_comm]
  rw [abs_of_nonneg (Real.rpow_nonneg (ha.trans_le (le_max_left _ _)).le _)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos ha (le_max_left _ _) (by linarith)) (abs_nonneg _)

end Kato
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
