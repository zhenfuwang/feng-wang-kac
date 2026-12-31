import FengWangKac.BoltzmannHSLqCompact
import FengWangKac.BoltzmannCenterIntegrated

/-! # Lower semicontinuity of the physical center dissipation along angular approximations -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



namespace Scheme

variable (S : Scheme b γ f)

def dissipation (n : ℕ) (t : ℝ) : ℝ :=
  Fisher.Center.diss (S.law n) (exponent γ n) (S.path n t)

def budget (φ : ℕ → ℕ) (t : ℝ) : ℝ≥0∞ :=
  liminf (fun n => ENNReal.ofReal (S.dissipation (φ n) t)) atTop

theorem dissipation_nonneg (ht : 0 ≤ t) (n : ℕ) : 0 ≤ S.dissipation n t :=
  Fisher.Center.diss_nonneg _ _ (S.positive n ht)

theorem dissipation_continuous (ht : 0 ≤ t) (n : ℕ) :
    ContinuousOn (S.dissipation n) (Icc 0 t) := by
  obtain ⟨_,_,_,_,_,hs⟩ := S.regular n t ht
  exact Fisher.Center.diss_continuous hs (S.first_law n).folded (S.kinetic n)

theorem dissipation_meas (ht : 0 ≤ t) (n : ℕ) :
    AEMeasurable (fun r => ENNReal.ofReal (S.dissipation n r)) (volume.restrict (Ioc 0 t)) :=
  (((S.dissipation_continuous ht n).mono Ioc_subset_Icc_self).aemeasurable
    measurableSet_Ioc).ennreal_ofReal

theorem budget_meas (ht : 0 ≤ t) (φ : ℕ → ℕ) :
    AEMeasurable (S.budget φ) (volume.restrict (Ioc 0 t)) :=
  by
    rw [show S.budget φ = fun t => ⨆ n : ℕ, ⨅ i : ℕ,
      ENNReal.ofReal (S.dissipation (φ (i+n)) t) from
      funext fun _ => liminf_eq_iSup_iInf_of_nat']
    exact AEMeasurable.iSup (fun n => AEMeasurable.iInf
      (fun i => S.dissipation_meas ht (φ (i+n))))

theorem Limit.center_lsc {S : Scheme b γ f} (h : S.Limit φ u)
    (ht : 0 ≤ t) (hg : SobolevSlice (u t) G) :
    center b γ (u t) G ≤ S.budget φ t := by
  apply lower_of_ultra
  intro 𝒰 hu K hk
  have hf := h.varying ht
  have hv := hf.root (laws := S.law ∘ φ) (gammas := exponent γ ∘ φ)
    (fun x => (S.full_limit x).comp h.strict.tendsto_atTop)
  apply jump_lower hu (h.weak_gradient ht hg hu) hf (h.positive_ae ht) hv
  filter_upwards [hk] with n hn
  exact (S.diss_eq (φ := φ) ht n).trans_le hn

theorem dissipation_integral (ht : 0 ≤ t) (n : ℕ) :
    2 * ENNReal.ofReal (Fisher.information (S.path n t)) +
      (∫⁻ r in Ioc 0 t, ENNReal.ofReal (S.dissipation n r)) ≤
      2 * ENNReal.ofReal (Fisher.information f) := by
  obtain ⟨_,_,_,_,_,hs⟩ := S.regular n t ht
  obtain ⟨_,_,_,_,hb,_⟩ := S.angular n
  have hi := Fisher.Center.integrated hs hb (S.kinetic n) (S.gap n)
    (square γ n) le_rfl ht le_rfl
  rw [S.initial,intervalIntegral.integral_of_le ht] at hi
  have hj : IntegrableOn (S.dissipation n) (Ioc 0 t) :=
    ((S.dissipation_continuous ht n).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 t)] S.dissipation n := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact S.dissipation_nonneg hr.1.le n
  have hp : 0 ≤ Fisher.information (S.path n t) :=
    mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hj hn,
    ← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_add
      (by positivity) (integral_nonneg_of_ae hn)]
  apply ENNReal.ofReal_le_ofReal
  change Fisher.information (S.path n t) + (∫ r in Ioc 0 t, S.dissipation n r) / 2 ≤
    Fisher.information f at hi
  linarith only [hi]

end Scheme

end Continuation.Viscosity
end FengWangKac.Boltzmann
