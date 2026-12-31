import FengWangKac.BoltzmannHSLqFour

/-! # A square-integrable lift of the velocity gradient to event space -/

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



theorem veil_mem : MemLp veil 2 volume := by
  have hm : Measurable veil := by unfold veil;fun_prop
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    (veil_int.mono' (hm.norm.pow_const (2:ℕ)).aestronglyMeasurable ?_)
  filter_upwards with v
  have hv : 0 < veil v := exp_pos _
  have he : veil v ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
  rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg hv.le,pow_two]
  exact mul_le_of_le_one_right hv.le he

def leg (G : Velocity → Velocity) (x : Event) : Velocity :=
  veil (before x).2 • G (before x).1

theorem Weak.leg (h : Weak volume 𝒰 Gs G) :
    Weak events 𝒰 (fun n => Viscosity.leg (Gs n)) (Viscosity.leg G) := by
  have hc : MemLp (fun _ : Direction => (1:ℝ)) 2 surface :=
    MemLp.of_bound aestronglyMeasurable_const 1 (ae_of_all _ fun _ => by simp)
  have he (V : Velocity → Velocity) :
      Viscosity.tensor (fun _ : Direction => (1:ℝ)) (Viscosity.tensor veil V) = Viscosity.leg V := by
    funext x
    unfold Viscosity.tensor
    rw [one_smul]
    rfl
  simpa only [he] using (h.tensor veil_mem).tensor hc

/-- The unweighted log-gradient represented by an L² half-density. -/
def weakScore (f : Velocity → ℝ) (G : Velocity → Velocity) (v : Velocity) :=
  (√(f v))⁻¹ • G v

def parallelScore (f : Velocity → ℝ) (G : Velocity → Velocity) (p : Pair) :=
  weakScore f G p.1 + weakScore f G p.2

def divisor (f : Velocity → ℝ) (x : Event) := √(f (before x).1) * veil (before x).2

theorem normalize_leg (f : Velocity → ℝ) (G : Velocity → Velocity) (A : ℝ) (x : Event) :
    (A / divisor f x) • leg G x = A • weakScore f G (before x).1 := by
  have hv : 0 < veil (before x).2 := exp_pos _
  rw [divisor,leg,weakScore,div_eq_mul_inv,mul_inv_rev,← mul_smul,← mul_smul]
  congr 1
  field_simp

theorem Varying.compose {A : ℕ → Ω → ℝ} {a : Ω → ℝ}
    (h : Varying μ A a) {T : Ω' → Ω} (ht : Measure.QuasiMeasurePreserving T μ' μ) :
    Varying μ' (fun n => A n ∘ T) (a ∘ T) :=
  ⟨fun n => (h.measurable n).comp ht.measurable,h.limit.comp ht.measurable,ht.ae h.tends⟩

theorem Varying.divisor (h : Varying volume seq f) :
    Varying events (fun n => Viscosity.divisor (seq n)) (Viscosity.divisor f) := by
  have ht : Measure.QuasiMeasurePreserving (fun x : Event => (before x).1) events volume :=
    Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst
  have hv : Measurable veil := by unfold veil;fun_prop
  have he : Measurable (fun x : Event => veil (before x).2) :=
    hv.comp (measurable_snd.comp measurable_fst)
  exact (h.sqrt.compose ht).mul ⟨fun _ => he,he,ae_of_all _ fun _ => tendsto_const_nhds⟩

theorem divisor_ae (hp : ∀ᵐ v ∂volume, 0 < f v) : ∀ᵐ x ∂events, divisor f x ≠ 0 := by
  have ht : Measure.QuasiMeasurePreserving (fun x : Event => (before x).1) events volume :=
    Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst
  filter_upwards [ht.ae hp] with x hx
  exact mul_ne_zero (Real.sqrt_pos_of_pos hx).ne' (exp_pos _).ne'

end Continuation.Viscosity
end FengWangKac.Boltzmann
