import Collision

namespace Joint
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem firstCounts :
    Joint.first.total = 600686363612160000 ∧
    Joint.first.cell false false false false false = 35153730835199424 ∧
    Joint.first.cell true false false false false = 2550963641496480 ∧
    Joint.first.cell false true false false false = 2603878390822464 ∧
    Joint.first.cell true true false false false = 35282331145524960 ∧
    Joint.first.cell false false true false false = 15387414791888160 ∧
    Joint.first.cell true false true false false = 1124775376712064 ∧
    Joint.first.cell false true true false false = 3884392057603680 ∧
    Joint.first.cell true true true false false = 53345781378417024 ∧
    Joint.first.cell false false false true false = 63017878006512576 ∧
    Joint.first.cell true false false true false = 4595183236919520 ∧
    Joint.first.cell false true false true false = 1450114869865536 ∧
    Joint.first.cell true true false true false = 19923873774971040 ∧
    Joint.first.cell false false true true false = 27598925491935840 ∧
    Joint.first.cell true false true true false = 2035612021959936 ∧
    Joint.first.cell false true true true false = 2194547819980320 ∧
    Joint.first.cell true true true true false = 30193778966270976 ∧
    Joint.first.cell false false false false true = 30193778966270976 ∧
    Joint.first.cell true false false false true = 2194547819980320 ∧
    Joint.first.cell false true false false true = 2035612021959936 ∧
    Joint.first.cell true true false false true = 27598925491935840 ∧
    Joint.first.cell false false true false true = 19923873774971040 ∧
    Joint.first.cell true false true false true = 1450114869865536 ∧
    Joint.first.cell false true true false true = 4595183236919520 ∧
    Joint.first.cell true true true false true = 63017878006512576 ∧
    Joint.first.cell false false false true true = 53345781378417024 ∧
    Joint.first.cell true false false true true = 3884392057603680 ∧
    Joint.first.cell false true false true true = 1124775376712064 ∧
    Joint.first.cell true true false true true = 15387414791888160 ∧
    Joint.first.cell false false true true true = 35282331145524960 ∧
    Joint.first.cell true false true true true = 2603878390822464 ∧
    Joint.first.cell false true true true true = 2550963641496480 ∧
    Joint.first.cell true true true true true = 35153730835199424 := by decide +kernel

theorem secondCounts :
    Joint.second.total = 126275059273298461047244800000 ∧
    Joint.second.cell false false false false false = 7389945425427542273113614720 ∧
    Joint.second.cell true false false false false = 536258361346753895291534400 ∧
    Joint.second.cell false true false false false = 547381991767444697277025920 ∧
    Joint.second.cell true true false false false = 7416979519744699999785028800 ∧
    Joint.second.cell false false true false false = 3234710878442809423613524800 ∧
    Joint.second.cell true false true false false = 236447980122895667566513920 ∧
    Joint.second.cell false true true false false = 816568956826415600604350400 ∧
    Joint.second.cell true true true false false = 11214241097521172053026942720 ∧
    Joint.second.cell false false false true false = 13247489476368025751953745280 ∧
    Joint.second.cell true false false true false = 965990025350949109548945600 ∧
    Joint.second.cell false true false true false = 304840183226784983927614080 ∧
    Joint.second.cell true true false true false = 4188356011212195313757851200 ∧
    Joint.second.cell false false true true false = 5801789691739551786733195200 ∧
    Joint.second.cell true false true true false = 427922197508707209489646080 ∧
    Joint.second.cell false true true true false = 461333356029081355235169600 ∧
    Joint.second.cell true true true true false = 6347274484014201402697697280 ∧
    Joint.second.cell false false false false true = 6347274484014201402697697280 ∧
    Joint.second.cell true false false false true = 461333356029081355235169600 ∧
    Joint.second.cell false true false false true = 427922197508707209489646080 ∧
    Joint.second.cell true true false false true = 5801789691739551786733195200 ∧
    Joint.second.cell false false true false true = 4188356011212195313757851200 ∧
    Joint.second.cell true false true false true = 304840183226784983927614080 ∧
    Joint.second.cell false true true false true = 965990025350949109548945600 ∧
    Joint.second.cell true true true false true = 13247489476368025751953745280 ∧
    Joint.second.cell false false false true true = 11214241097521172053026942720 ∧
    Joint.second.cell true false false true true = 816568956826415600604350400 ∧
    Joint.second.cell false true false true true = 236447980122895667566513920 ∧
    Joint.second.cell true true false true true = 3234710878442809423613524800 ∧
    Joint.second.cell false false true true true = 7416979519744699999785028800 ∧
    Joint.second.cell true false true true true = 547381991767444697277025920 ∧
    Joint.second.cell false true true true true = 536258361346753895291534400 ∧
    Joint.second.cell true true true true true = 7389945425427542273113614720 := by decide +kernel

end Joint
