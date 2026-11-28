import LinftySVP.Layered.Impl.Terminal.OneSidedRow

/-! Enter and leave the successful seek from the actual parked light-group
slots. Both an empty left interval and an empty right interval are covered. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Termination.NoPairs
open Algorithm Structured Kit Directory

def startLoads : List Load := [(151,22),(145,26)]
def setupRows := Machine.loadSlot 140 Machine.Slot.groupStart ++ Machine.saveSlot Machine.Slot.currentLeft 140 ++
  loads startLoads ++ [.mul 141 151 145] ++ Machine.saveSlot Machine.Slot.position 141
def setupWrites (s : ℕ) := ({140,141,145,151,245}:Finset ℕ) ∪ {s+24,s+25}
def seekLoads : List Load := [(140,24),(141,25),(145,26),(146,14),(147,15),(150,10),(151,22),(152,23)]
def seekOps := loads seekLoads++[Named.Op.const (178 : Fin 256) 1]

end LinftySVP.Layered.Main.Impl.Terminal.Termination.NoPairs
