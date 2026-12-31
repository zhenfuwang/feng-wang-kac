import FengWangKac.BoltzmannHSUhCenter

/-! # Passing the supporting functional through the cutoff collision integral -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.Hessian
open Appendix
open Appendix.Regularized Appendix.Regularized.Transport

variable {v w ξ η : Velocity} {f g : Velocity → ℝ}
variable {A B C D K L M R T a c p r t s δ ε ρ τ γ θ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {q q' : Pair} {x : Event} {i : Fin 3}
variable {E : Axes} {h : coeff} {ℓ : Covector} {e : Velocity → Axes} {k : Velocity → coeff}

def supportTest (p : ℝ) (E : Axes) (h : coeff) (ℓ : Covector)
    (J : ℝ) (H K : Fin 3 → ℝ) :=
  ∑ i, (p * h i ^ (p-1) * (2*ℓ (E i)*H i - ℓ (E i)^2*J - K i) - (p-1)*h i^p*J)

theorem supportTest_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (p : ℝ) (E : Axes) (h : coeff) (ℓ : Covector) {J : α → ℝ}
    {H K : Fin 3 → α → ℝ} (hJ : Integrable J μ)
    (hH : ∀ i, Integrable (H i) μ) (hK : ∀ i, Integrable (K i) μ) :
    (∫ x, supportTest p E h ℓ (J x) (fun i => H i x) (fun i => K i x) ∂μ) =
      supportTest p E h ℓ (∫ x, J x ∂μ) (fun i => ∫ x, H i x ∂μ)
        (fun i => ∫ x, K i x ∂μ) := by
  let P (i : Fin 3) (x : α) := 2*ℓ (E i)*H i x - ℓ (E i)^2*J x - K i x
  have hi (i : Fin 3) : Integrable (P i) μ :=
    (((hH i).const_mul _).sub (hJ.const_mul _)).sub (hK i)
  unfold supportTest
  refine (integral_finset_sum (f := fun i x => p*h i^(p-1)*P i x - (p-1)*h i^p*J x)
    Finset.univ (fun i _ => ((hi i).const_mul _).sub (hJ.const_mul _))).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_sub ((hi i).const_mul _) (hJ.const_mul _),
    integral_const_mul,integral_const_mul]
  have hi' : Integrable (fun x => 2*ℓ (E i)*H i x - ℓ (E i)^2*J x) μ :=
    ((hH i).const_mul _).sub (hJ.const_mul _)
  unfold P
  rw [integral_sub hi' (hK i),
    integral_sub ((hH i).const_mul _) (hJ.const_mul _),integral_const_mul,integral_const_mul]

theorem center_sample (hf : Datum f C a L) (p : ℝ)
    (e : Velocity → Axes) (k : Velocity → coeff) (v : Velocity)
    (hx : 0 < X.1) (θ : ℝ) :
    samplesAt (centerEvent p e k f) v (X,θ) =
      supportTest p (e v) (k v) (Appendix.Regularized.slope f v) (sample (scattering f θ) v X)
        (fun i => sample (fixed (scattering f θ) (e v i)) v X)
        (fun i => sample (fixed (fixed (scattering f θ) (e v i)) (e v i)) v X) := by
  change centerEvent p e k f (hit v X θ) = _
  have hv : (before (hit v X θ)).1 = v := rfl
  simp only [centerEvent,hv,centerEval,Finset.mul_sum,← Finset.sum_sub_distrib,supportTest]
  apply Finset.sum_congr rfl
  intro i _
  unfold sample
  rw [center_second hf v (e v i) hx θ,center_first hf v (e v i) hx θ,
    ← hit_change hf.density v hx θ,massChange,hv]
  ring

theorem linear_spin (hf : Datum f C a L) (hγ : VerySoft γ) (hθ : FoldAngle θ)
    (p : ℝ) (he : ∀ v, Orthonormal ℝ (e v)) (k : Velocity → coeff) (v : Velocity) :
    (∫ X, samplesAt (centerEvent p e k f) v (X,θ) ∂spinLaw γ) =
      supportTest p (e v) (k v) (Appendix.Regularized.slope f v) (rayAverage γ (scattering f θ) v)
        (fun i => rayAverage γ (fixed (scattering f θ) (e v i)) v)
        (fun i => rayAverage γ (fixed (fixed (scattering f θ) (e v i)) (e v i)) v) := by
  obtain ⟨M,hj⟩ := datum_jet hf
  have hd := scattering_decay hf.smooth hj hθ
  refine Eq.trans (integral_congr_ae ((spinLaw_pos γ).mono fun _ hx =>
    center_sample hf p e k v hx θ)) ?_
  exact supportTest_integral _ _ _ _ (hd.integrable hγ v)
    (fun i => hd.fixed_int hγ v ((he v).norm_eq_one i))
    (fun i => hd.twice_fixed_int hγ v ((he v).norm_eq_one i) ((he v).norm_eq_one i))

theorem linear_angle (hf : Datum f C a L) (hb : b.Folded) (hc : b.Cutoff)
    (hγ : VerySoft γ) (p : ℝ) (he : ∀ v, Orthonormal ℝ (e v))
    (k : Velocity → coeff) (v : Velocity) :
    (∫ θ, ∫ X, samplesAt (centerEvent p e k f) v (X,θ) ∂spinLaw γ ∂angleMeasure b) =
      linear p (e v) (k v) (Appendix.Regularized.slope f v) v (Q (full b γ) f f) := by
  letI := hc.angleFinite
  obtain ⟨M,h,h'⟩ := scattering_families hf hb
  refine Eq.trans (integral_congr_ae ((angleMeasure_range hb).mono fun _ hθ =>
    linear_spin hf hγ hθ p he k v)) ?_
  refine (supportTest_integral _ _ _ _ (h.angle_int hγ v)
    (fun i => (h.direction hγ v (e v i)).1)
    (fun i => (h.second h' hγ v (e v i) ((he v).norm_eq_one i)).1)).trans ?_
  rw [operator_mean hf hb hc hγ]
  unfold linear supportTest
  apply Finset.sum_congr rfl
  intro i _
  rw [(h.second h' hγ v (e v i) ((he v).norm_eq_one i)).2,(h.direction hγ v (e v i)).2]
  rfl

theorem linear_law (hf : Datum f C a L) (hb : b.Folded) (hc : b.Cutoff)
    (hγ : VerySoft γ) (he : ∀ v, Orthonormal ℝ (e v))
    (hm : Measurable (centerEvent p e k f))
    (hi : Integrable (centerEvent p e k f) (full b γ).law) :
    (∫ v, linear p (e v) (k v) (Appendix.Regularized.slope f v) v (Q (full b γ) f f)) =
      ∫ x, centerEvent p e k f x ∂(full b γ).law := by
  rw [integral_samples hm hi]
  exact integral_congr_ae (Eventually.of_forall fun v => (linear_angle hf hb hc hγ p he k v).symm)

end Fisher.Hessian
end FengWangKac.Boltzmann
