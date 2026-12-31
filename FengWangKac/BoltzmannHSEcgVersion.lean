import FengWangKac.BoltzmannHSEcgTransfer

/-! # A Borel representative agreeing with the local cone limit at regular points -/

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

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior


namespace Bootstrap

variable {j j₀ : Direction → ℝ}

open scoped Classical

namespace Flow

namespace Raw
variable {J : Spin} {F₁ : Spin → ℝ}
def version (f : Velocity → ℝ) (x : Velocity) :=
  max 0 (liminf (fun n : ℕ => mean ((n:ℝ)+1)⁻¹ f x) atTop)

theorem version_meas (hf : Density f) : Measurable (version f) :=
  measurable_const.max (Measurable.liminf (f := fun n : ℕ => mean ((n:ℝ)+1)⁻¹ f)
    fun n => (((probe_cone (by positivity : (0:ℝ) < ((n:ℝ)+1)⁻¹)).sample_cont hf).div_const
      _).measurable)

theorem version_limit (h : Tendsto (fun r => mean r f x) (𝓝[>] 0) (𝓝 C))
    (hc : 0 ≤ C) : version f x = C := by
  have ht : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_atTop_mono
      (fun n : ℕ => le_add_of_nonneg_right (show (0:ℝ) ≤ 1 from zero_le_one) :
        (fun n : ℕ => (n:ℝ)) ≤ fun n : ℕ => (n:ℝ)+1) tendsto_natCast_atTop_atTop)
  exact (congrArg (max (0:ℝ)) (h.comp ht).liminf_eq).trans (max_eq_right hc)

theorem version_ae (hf : Density f) : version f =ᵐ[volume] f := by
  have hh := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume
    hf.integrable.locallyIntegrable 0
  filter_upwards [hh] with x hx
  have ht := hx (fun _ => x) id (show Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝[>] 0) from tendsto_id)
    (Eventually.of_forall fun _ => mem_closedBall_self (by simp))
  have hu := ht.const_mul (16:ℝ)
  rw [mul_zero] at hu
  refine version_limit ?_ (hf.nonneg x)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hu
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [Real.dist_eq]
  exact average_error hf hr x

theorem version_density (hf : Density f) : Density (version f) :=
  ⟨version_meas hf,fun _ => le_max_left _ _,hf.integrable.congr (version_ae hf).symm,
    (integral_congr_ae (version_ae hf)).trans hf.mass⟩

theorem at_regular (hf : Density f) (hg : Controlled (value f) (X+4) M δ)
    (hM : 0 ≤ M) (hδ : 0 < δ) (hx : ‖x‖ ≤ X) :
    version f x = value f x := by
  refine version_limit ?_ (hg.1 x (by linarith)).1
  have ht := ((continuousAt_id.rpow_const (Or.inr hδ.le)).tendsto.const_mul M).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0) (a := (0:ℝ)))
  simp only [id_eq,Real.zero_rpow hδ.ne',mul_zero] at ht
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 4)] with r hr
  have ha := area_pos hr.1
  rw [Real.dist_eq,mean,show sample (cone r) f x / area r - value f x =
    (sample (cone r) f x - area r * value f x) / area r by
      rw [sub_div,mul_div_cancel_left₀ _ ha.ne'],abs_div,abs_of_pos ha,div_le_iff₀ ha,mul_comm _ (area r)]
  exact sample_const (y := x) (R := r) hf hg hM hδ.le hr.1 hx (by simp) hr.2

end Raw
end Flow
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
