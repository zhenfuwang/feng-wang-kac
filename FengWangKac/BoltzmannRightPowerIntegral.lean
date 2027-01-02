import FengWangKac.BoltzmannRightPowerKernel

/-! # A single time integral pays for pressure growth across all dyadic radii -/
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
variable {j q θ₀ c₀ C₀ η₀ r₀ δ₀ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ Y₀ H₁ H₂ H₃ δ₁ : ℝ}
namespace RightPower
open RightEnd
variable {b₁ b₂ R₁ R₂ K₂ : ℝ}
open LocalMass.Interior CriticalBand Sharp.Rosenthal CapMass Partial
open MassTime (radius_pos radius_one twice)
variable {Z₁ : ℝ → ℝ} {k : ℕ} {A₂ A₃ K₁ α₁ V₀ : ℝ}

/-- A common critical mass estimate for almost every time. -/
def Mass (u : ℝ → Velocity → ℝ) (s d α : ℝ) (Z : ℝ → ℝ) :=
  ∀ᵐ t ∂volume.restrict (Ioc s (s+d)), ∀ i : ℕ,
    CapMass.peak (u t) (MassTime.radius i) ≤ Z t * MassTime.radius i^α

theorem start (hν : 0 < ν) (hd : 0 < d) (hi : i < n) (hK : K ∈ Icc (1:ℝ) M) :
    cutoff ν d M n ≤ ratio ν*waitAt ν d K i := by
  have hp := radius_pos i
  have hk := one_pos.trans_le hK.1
  apply mul_le_mul_of_nonneg_left _ (ratio_mem hν).1.le
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (radius_pos n).le (MassTime.radius_anti hi.le)
      hν.le) hd.le) (hk.trans_le hK.2).le) (div_le_div_of_nonneg_left
        (mul_nonneg hd.le (Real.rpow_nonneg hp.le _)) hk hK.2)

def away (s d δ q : ℝ) (Z : ℝ → ℝ) :=
  (Ioc (s+δ) (s+d)).indicator (weighted s δ q Z)

theorem Mass.schedule (hw : Mass u s d (κ+ν-ν*q) Z₁) (n : ℕ)
    (hν : 0 < ν) (hd : d ∈ Ioc (0:ℝ) 1) (hq : 0 < q) (hM : 0 < M)
    (hδ : δ ∈ Ioc (0:ℝ) (cutoff ν d M n))
    (hz : ∀ t, 0 ≤ Z₁ t) (hi : IntegrableOn Z₁ (Ioc s (s+d))) :
    Schedule u s κ ν d q M n
      (RightEnd.primitive s (away s d δ q Z₁)) := by
  let Y := away s d δ q Z₁
  have hy : IntegrableOn Y (Ioc s (s+d)) :=
    (weighted_int hδ.1 hq.le hi).indicator measurableSet_Ioc
  constructor
  · intro a ha b hb hab
    rw [← sub_nonneg,primitive_sub hy ha.1 hab hb.2]
    exact integral_nonneg (fun t => indicator_nonneg (fun z _ => weighted_nn hδ.1 hz s q z) t)
  intro i hn K hK L _ h
  let a := waitAt ν d K i
  have hk := one_pos.trans_le hK.1
  have hr := ratio_mem hν
  have hp := radius_pos i
  have ha := wait_pos hd.1 hk ν i
  have h₀ := wait_small hd.1 hK.1 hν i
  have h₁ := mul_nonneg hr.1.le ha.le
  have h₂ := mul_le_of_le_one_left ha.le hr.2.le
  have h₃ : s+ratio ν*a ≤ s+a := by unfold a; linarith only [h₂]
  have hsub : Ioc (s+ratio ν*a) (s+a) ⊆ Ioc s (s+d) :=
    Ioc_subset_Ioc (le_add_of_nonneg_right h₁) (add_le_add_left h₀ s)
  have hi' := hy.mono_set hsub
  have hh : (∫ t in Ioc (s+ratio ν*a) (s+a), L) ≤
      ∫ t in Ioc (s+ratio ν*a) (s+a), Y t / K^q * MassTime.radius i^(κ+ν) := by
    refine integral_mono_ae (integrableOn_const measure_Ioc_lt_top.ne)
      ((hi'.div_const _).mul_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_mono (Measure.restrict_mono hsub le_rfl) hw] with t ht ht'
    have hv : s+cutoff ν d M n < t :=
      lt_of_le_of_lt (add_le_add_left (start hν hd.1 hn hK) s) ht.1
    have hv' := lt_of_le_of_lt (add_le_add_left hδ.2 s) hv
    have he : Y t = weighted s (cutoff ν d M n) q Z₁ t := by
      unfold Y away
      rw [indicator_of_mem (show t ∈ Ioc (s+δ) (s+d) from ⟨hv',(hsub ht).2⟩),
        weighted,weighted,max_eq_right (by linarith only [hv']),
        max_eq_right (by linarith only [hv])]
    rw [he]
    exact (h _ ht).trans ((ht' i).trans (RightPower.convert hν hd hM hn hK ht.2 hq (hz t) κ))
  rw [setIntegral_const,Real.volume_real_Ioc_of_le h₃,smul_eq_mul,integral_mul_const,
    integral_div] at hh
  rw [primitive_sub hy h₁ h₂ h₀]
  rw [show (s+a-(s+ratio ν*a))*L=L*((1-ratio ν)*a) by ring] at hh
  exact hh

end RightPower
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
