import FengWangKac.BoltzmannHSLqScalar

/-! # Weak convergence of tensor products with a fixed square-integrable factor -/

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



def tensor (g : Ω' → ℝ) (V : Ω → Velocity) (x : Ω × Ω') := g x.2 • V x.1

variable {g : Ω' → ℝ}

omit [MeasurableSpace Ω] [MeasurableSpace Ω'] in
theorem tensor_sq (g : Ω' → ℝ) (V : Ω → Velocity) (x : Ω × Ω') :
    ‖tensor g V x‖^2 = ‖V x.1‖^2 * g x.2^2 := by
  rw [tensor,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_comm]

theorem tensor_mem (hg : MemLp g 2 μ') (hV : MemLp V 2 μ) :
    MemLp (tensor g V) 2 (μ.prod μ') := by
  have hm : AEStronglyMeasurable (tensor g V) (μ.prod μ') :=
    (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).smul
      (hV.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  simp_rw [tensor_sq]
  exact ((memLp_two_iff_integrable_sq_norm hV.aestronglyMeasurable).mp hV).mul_prod
    hg.integrable_sq

theorem tensor_vec (hg : MemLp g 2 μ') (hV : MemLp V 2 μ) :
    vec (μ.prod μ') (tensor g (vec μ V)) = vec (μ.prod μ') (tensor g V) := by
  rw [vec_eq (tensor_mem hg (Lp.memLp _)),vec_eq (tensor_mem hg hV)]
  apply MemLp.toLp_congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (vec_ae hV)] with p hp
  exact congrArg (g p.2 • ·) hp

def tensorMap (μ : Measure Ω) (hg : MemLp g 2 μ') : Field μ →ₗ[ℝ] Field (μ.prod μ') where
  toFun X := vec (μ.prod μ') (tensor g X)
  map_add' X Y := by
    rw [← vec_add (tensor_mem hg (Lp.memLp X)) (tensor_mem hg (Lp.memLp Y)),
      vec_eq (tensor_mem hg (Lp.memLp _)),vec_eq
        ((tensor_mem hg (Lp.memLp X)).add (tensor_mem hg (Lp.memLp Y)))]
    apply MemLp.toLp_congr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add X Y)] with p hp
    simp only [tensor,hp,Pi.add_apply,smul_add]
  map_smul' c X := by
    rw [RingHom.id_apply,← vec_smul c (tensor_mem hg (Lp.memLp X)),
      vec_eq (tensor_mem hg (Lp.memLp _)),vec_eq ((tensor_mem hg (Lp.memLp X)).const_smul c)]
    apply MemLp.toLp_congr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_smul c X)] with p hp
    simp only [tensor,hp,Pi.smul_apply]
    exact smul_comm _ _ _

variable [SFinite μ] [SFinite μ']

theorem tensor_norm (hg : MemLp g 2 μ') (X : Field μ) :
    ‖tensorMap μ hg X‖ = √(∫ y, g y^2 ∂μ') * ‖X‖ := by
  change ‖vec (μ.prod μ') (tensor g X)‖ = _
  rw [← Real.sqrt_sq (norm_nonneg _),vec_square (tensor_mem hg (Lp.memLp X))]
  simp_rw [tensor_sq]
  rw [integral_prod_mul (fun x => ‖X x‖^2) (fun y => g y^2),
    ← vec_square (Lp.memLp X),vec_recover,mul_comm,
    Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]

theorem Weak.tensor (h : Weak μ 𝒰 Vs V) (hg : MemLp g 2 μ') :
    Weak (μ.prod μ') 𝒰 (fun n => Viscosity.tensor g (Vs n)) (Viscosity.tensor g V) :=
  h.linear (Viscosity.tensor g) ((tensorMap μ hg).mkContinuous _
    (fun X => (tensor_norm hg X).le)) (fun _ => tensor_mem hg) (fun _ hv => (tensor_vec hg hv).symm)

end Continuation.Viscosity
end FengWangKac.Boltzmann
