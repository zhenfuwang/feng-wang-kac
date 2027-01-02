import FengWangKac.BoltzmannRibbonPatchVolume

/-! # Volume of a strip by averaging translations -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Transverse
open Fisher.LocalCap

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
variable {Ω Ω' : Set Velocity} {u₁ u₂ e₁' e₂' : Velocity} {a₂ b₂ c₂ h₃ : ℝ}
variable {G₁ G₂ G₃ : ℝ} {μ : Measure Velocity}

/-- A segment of translations of the smaller set stays in the larger
set. The time spent by any translated point in the smaller set is at
most twice the width. -/
theorem sweep (ho : MeasurableSet Ω) (ht : MeasurableSet Ω')
    (hfin : volume Ω' ≠ ⊤) (he : ‖v‖ = 1) (ha : 0 < a) (hR : 0 < R)
    (h₀ : ∀ z ∈ Ω, |⟪v,z⟫_ℝ| ≤ a)
    (hh : ∀ z ∈ Ω, ∀ t ∈ Icc (0:ℝ) R, z - t • v ∈ Ω') :
    volume.real Ω ≤ volume.real Ω' * (2*a)/R := by
  let I := Icc (0:ℝ) R
  let F := fun t : ℝ => fun z : Velocity => Ω.indicator (fun _ => (1:ℝ)) (z+t • v)
  have hm : Measurable (Function.uncurry F) :=
    (measurable_const.indicator ho).comp (measurable_snd.add (measurable_fst.smul measurable_const))
  have hk : Integrable (Ω'.indicator (fun _ => (1:ℝ))) :=
    (integrableOn_const hfin).integrable_indicator ht
  have hi : Integrable (Function.uncurry F) ((volume.restrict I).prod volume) := by
    have h : Integrable (fun _ : ℝ => (1:ℝ)) (volume.restrict I) :=
      integrableOn_const measure_Icc_lt_top.ne
    refine (h.mul_prod hk).mono' hm.aestronglyMeasurable ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := volume.restrict I)
      (ν := (volume : Measure Velocity))).ae
      (ae_restrict_mem (show MeasurableSet I from measurableSet_Icc))] with p ht'
    rcases p with ⟨t,z⟩
    change t ∈ I at ht'
    change ‖F t z‖ ≤ 1 * Ω'.indicator (fun _ => (1:ℝ)) z
    rw [one_mul]
    by_cases hz : z+t • v ∈ Ω
    · have he' := hh _ hz _ ht'
      rw [add_sub_cancel_right] at he'
      simp [F,hz,he']
    rw [show F t z = 0 from indicator_of_notMem hz _,norm_zero]
    exact indicator_nonneg (fun _ _ => zero_le_one) _
  have hh' (z : Velocity) : (∫ t in I, F t z) ≤ Ω'.indicator (fun _ => 2*a) z := by
    by_cases hz : z ∈ Ω'
    · rw [indicator_of_mem hz]
      let J := Icc (-a-⟪v,z⟫_ℝ) (a-⟪v,z⟫_ℝ)
      have hj : Integrable (J.indicator (fun _ => (1:ℝ))) :=
        (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
      have hle : (fun t => F t z) ≤ J.indicator (fun _ => (1:ℝ)) := by
        intro t
        dsimp only
        by_cases ht : z+t • v ∈ Ω
        · have h := abs_le.mp (h₀ _ ht)
          rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he] at h
          have hm : t ∈ J := ⟨by linarith,by linarith⟩
          simp [F,ht,hm]
        rw [show F t z = 0 from indicator_of_notMem ht _]
        exact indicator_nonneg (fun _ _ => zero_le_one) _
      have hp : ∀ t, 0 ≤ F t z := fun t => indicator_nonneg (fun _ _ => zero_le_one) _
      have hf : Integrable (fun t => F t z) := hj.mono'
        ((hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
        (ae_of_all _ fun t => (Real.norm_of_nonneg (hp t)).trans_le (hle t))
      refine (setIntegral_le_integral hf (ae_of_all _ hp)).trans
        ((integral_mono hf hj hle).trans_eq ?_)
      rw [integral_indicator (show MeasurableSet J from measurableSet_Icc),setIntegral_const,
        smul_eq_mul,show J = _ from rfl,Real.volume_real_Icc_of_le (by linarith)]
      ring
    rw [indicator_of_notMem hz]
    exact le_of_eq (integral_eq_zero_of_ae (by
      filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Icc)] with t ht
      exact indicator_of_notMem (show z+t • v ∉ Ω from fun h =>
        hz (by simpa using hh _ h _ ht)) _))
  have h := integral_mono hi.integral_prod_right
    ((integrableOn_const (C := 2*a) hfin).integrable_indicator ht) hh'
  simp only [Function.uncurry_apply_pair] at h
  rw [← integral_integral_swap hi,integral_indicator ht,setIntegral_const,smul_eq_mul] at h
  have he' (t) : (∫ z, F t z) = volume.real Ω := by
    unfold F
    rw [integral_add_right_eq_self,integral_indicator ho,setIntegral_const,smul_eq_mul,mul_one]
  simp_rw [he'] at h
  rw [setIntegral_const,smul_eq_mul,show I = Icc (0:ℝ) R from rfl,
    Real.volume_real_Icc_of_le hR.le,sub_zero,mul_comm] at h
  exact (le_div_iff₀ hR).mpr h

end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity
