-- PRFRST Example 03: Set Preimages & Topological Continuity Forest
-- Self-contained pure Lean 4 formalization verified by the Lean 4 kernel.

def SetP (α : Type) : Type := α → Prop
def Mem {α : Type} (x : α) (U : SetP α) : Prop := U x
def Preimage {X Y : Type} (f : X → Y) (U : SetP Y) : SetP X := fun x => U (f x)
def SetInter {α : Type} (U V : SetP α) : SetP α := fun x => U x ∧ V x

structure TopSpace (X : Type) where
  IsOpen : SetP X → Prop

def ContinuousMap {X Y : Type} (TX : TopSpace X) (TY : TopSpace Y) (f : X → Y) : Prop :=
  ∀ U : SetP Y, TY.IsOpen U → TX.IsOpen (Preimage f U)

theorem preimage_inter_law (X Y : Type) (f : X → Y) (U V : SetP Y) (x : X) :
    Mem x (Preimage f (SetInter U V)) ↔ Mem x (Preimage f U) ∧ Mem x (Preimage f V) := by
  constructor
  · intro h_in
    exact h_in
  · intro h_pair
    exact h_pair

theorem open_pair_preserved {X Y : Type} {TX : TopSpace X} {TY : TopSpace Y}
    (f : X → Y) (hf : ContinuousMap TX TY f) (U V : SetP Y) (hU : TY.IsOpen U) (hV : TY.IsOpen V) :
    TX.IsOpen (Preimage f U) ∧ TX.IsOpen (Preimage f V) := by
  constructor
  · apply hf
    exact hU
  · apply hf
    exact hV

theorem continuous_comp_open_pair {X Y Z : Type} (TX : TopSpace X) (TY : TopSpace Y) (TZ : TopSpace Z)
    (f : X → Y) (g : Y → Z) (hf : ContinuousMap TX TY f) (hg : ContinuousMap TY TZ g)
    (A B : SetP Z) (hA : TZ.IsOpen A) (hB : TZ.IsOpen B) :
    TX.IsOpen (Preimage f (Preimage g A)) ∧ TX.IsOpen (Preimage f (Preimage g B)) := by
  have h_mid : TY.IsOpen (Preimage g A) ∧ TY.IsOpen (Preimage g B) := by
    apply open_pair_preserved g hg A B hA hB
  constructor
  · apply hf
    exact h_mid.left
  · apply hf
    -- Intentional open subgoal (`sorry`) to demonstrate mixed proven/open branches:
    sorry
